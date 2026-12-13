#include "evstream.h"
#include "hci_usb.h"
#include "log.h"
#include "usb_desc.h"
#include "util.h"

#include <sys/ioctl.h>
#include <sys/types.h>

#include <dev/usb/usb.h>
#include <dev/usb/usb_ioctl.h>

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

#define NODE        "/dev/ugen0.2"     /* where the chip is on a PS5 fat; looked for elsewhere if not */
static char g_node[32];

/* The endpoints are read from the chip's configuration descriptor. These are
 * a layout used only if the descriptor cannot be read: on a PS5 fat with
 * firmware 10.01 it is wrong (events come on
 * 0x81 and ACL on 0x82), which is why the descriptor is trusted instead. */
#define EP_EVENTS_DEFAULT   0x82
#define EP_ACL_IN_DEFAULT   0x81
#define EP_ACL_OUT_DEFAULT  0x01
#define MPS_EVENTS_DEFAULT  16

/* Reads kept pending to win packets from the system's driver. The kernel
 * caps the transfers one process may have open (around 65), so events get
 * buffers sized for the largest event and ACL reads take the rest. */
#define N_EVENT_RD  48
#define N_ACL_RD    8
#define ACL_BUF     HCI_PKT_MAX

#define X_ACL_OUT   (N_EVENT_RD + N_ACL_RD)
#define X_ACL_OUT2  (X_ACL_OUT + 1)     /* the chip's second bulk OUT, tried if the first never finishes */
#define N_XFER      (X_ACL_OUT2 + 1)

#define RING        64

typedef struct {
    unsigned char pkt[RING][HCI_PKT_MAX];
    int len[RING];
    int head, count;
} ring;

typedef struct {
    int fd;
    struct usb_fs_endpoint ep[N_XFER];
    void *bufp[N_XFER][1];
    uint32_t lenp[N_XFER][1];
    unsigned char buf[N_XFER][ACL_BUF];
    unsigned char busy[N_XFER];
    int defer_acl;
    int n_event, n_acl;             /* reads actually opened */
    int dead;                       /* the device went away */
    ring events, acl;

    /* The HCI function in use and its endpoints. */
    int iface;                      /* its interface number: where commands go */
    uint8_t ep_events, ep_acl_in, ep_acl_out, ep_acl_out2;
    int out_idx;                    /* the OUT transfer in use: X_ACL_OUT or X_ACL_OUT2 */
    int out2_open;
    int out_done_logged;
    int ev_read_len;                /* one packet of the events endpoint */
    int n_functions;                /* how many the chip has, for the log */
    evstream es;

    /* What was seen, for diag(). */
    struct usb_device_descriptor dd;
    int dd_ok;
    unsigned reads_done, reads_empty, status_hist[48];
    unsigned events_seen, acl_seen;
    unsigned acl_read_ok, acl_read_bad, acl_trace, acl_tail, completion_trace;
    unsigned char sample[12][24];
    int sample_len[12], n_sample;
    unsigned char last_cmd[40];
    int last_cmd_len;
    int first_idx, first_len, first_frames;     /* the first read to finish */
    unsigned char first_bytes[16];
} usb_ctx;

static usb_ctx g_ctx;

/* ---- packet rings -------------------------------------------------------- */

static void ring_put(ring *r, const unsigned char *p, int n)
{
    if (n > HCI_PKT_MAX) n = HCI_PKT_MAX;
    if (r->count == RING) {             /* full: the oldest goes */
        r->head = (r->head + 1) % RING;
        r->count--;
    }
    {
        int slot = (r->head + r->count) % RING;
        memcpy(r->pkt[slot], p, (size_t)n);
        r->len[slot] = n;
        r->count++;
    }
}

static int ring_get(ring *r, unsigned char *out, int max)
{
    int n;

    if (!r->count) return 0;
    n = r->len[r->head] < max ? r->len[r->head] : max;
    memcpy(out, r->pkt[r->head], (size_t)n);
    r->head = (r->head + 1) % RING;
    r->count--;
    return n;
}

/* ---- transfers ----------------------------------------------------------- */

static int xfer_open(usb_ctx *c, int index, int ep_addr, int size)
{
    struct usb_fs_open op;

    memset(&op, 0, sizeof op);
    op.ep_index = (uint8_t)index;
    op.ep_no = (uint8_t)ep_addr;
    op.max_bufsize = (uint32_t)size;
    op.max_frames = 1;
    if (ioctl(c->fd, USB_FS_OPEN, &op) != 0) {
        log_line("usb: open endpoint %#x as transfer %d: errno %d", ep_addr, index, errno);
        return 0;
    }
    return 1;
}

static int xfer_start(usb_ctx *c, int index, int length)
{
    struct usb_fs_start st;

    c->lenp[index][0] = (uint32_t)length;
    c->ep[index].nFrames = 1;
    c->ep[index].aFrames = 0;
    c->ep[index].status = 0;
    memset(&st, 0, sizeof st);
    st.ep_index = (uint8_t)index;
    if (ioctl(c->fd, USB_FS_START, &st) != 0) {
        log_line("usb: start transfer %d: errno %d", index, errno);
        if (errno == ENXIO || errno == ENODEV || errno == EIO || errno == EBADF) c->dead = 1;
        return 0;
    }
    c->busy[index] = 1;
    return 1;
}

/* A finished read ends on a short packet, so it holds whole HCI packets
 * unless the system's read took the start of one: a trailing part that
 * does not add up is dropped. */
static void event_done(void *ctx, const uint8_t *ev, int len)
{
    usb_ctx *c = ctx;

    c->events_seen++;
    if (c->n_sample < 12) {
        int k = len < 24 ? len : 24;
        memcpy(c->sample[c->n_sample], ev, (size_t)k);
        c->sample_len[c->n_sample++] = k;
    }
    ring_put(&c->events, ev, len);
}

static void split_read(usb_ctx *c, int index)
{
    const unsigned char *p = c->buf[index];
    int n = (int)c->lenp[index][0], off = 0;

    if (index < N_EVENT_RD) {           /* a piece of the event stream */
        evstream_feed(&c->es, p, n, now_ms(), event_done, c);
        return;
    }
    if (c->acl_trace < 40 && n > 0) {
        c->acl_trace++;
        if (n >= 4) log_line("BT10F42: raw ACL n=%d flags=%04x declared=%u", n, le16(p), le16(p+2));
        else log_line("BT10F42: short ACL n=%d", n);
    }
    while (off + 4 <= n) {              /* ACL: whole packets */
        int total = 4 + (int)le16(p + off + 2);
        if (off + total > n) break;
        c->acl_seen++;
        ring_put(&c->acl, p + off, total);
        off += total;
    }
    if (off != n) c->acl_tail++;
}

static int reap(usb_ctx *c)
{
    struct usb_fs_complete done;
    int any = 0;

    for (;;) {
        memset(&done, 0, sizeof done);
        if (ioctl(c->fd, USB_FS_COMPLETE, &done) != 0) break;
        any = 1;
        if (done.ep_index >= N_XFER) continue;
        c->busy[done.ep_index] = 0;
        if (done.ep_index == X_ACL_OUT || done.ep_index == X_ACL_OUT2) {
            if (c->ep[done.ep_index].status)
                log_line("usb: ACL out status %u", (unsigned)c->ep[done.ep_index].status);
            else if (!c->out_done_logged) {
                c->out_done_logged = 1;
                log_line("usb: first ACL packet written on endpoint %#x",
                         done.ep_index == X_ACL_OUT ? c->ep_acl_out : c->ep_acl_out2);
            }
            continue;
        }
        if (c->reads_done == 0) {
            int n = (int)c->lenp[done.ep_index][0];
            c->first_idx = done.ep_index;
            c->first_len = n;
            c->first_frames = c->ep[done.ep_index].aFrames;
            memcpy(c->first_bytes, c->buf[done.ep_index], n < 16 ? (size_t)n : 16);
        }
        if (done.ep_index >= N_EVENT_RD) {
            if (c->ep[done.ep_index].status == 0 && c->ep[done.ep_index].aFrames && c->lenp[done.ep_index][0]) c->acl_read_ok++;
            else c->acl_read_bad++;
        }
        c->reads_done++;
        {
            unsigned st = (unsigned)c->ep[done.ep_index].status;
            c->status_hist[st < 47 ? st : 47]++;
        }
        if (c->ep[done.ep_index].status == 0 && c->ep[done.ep_index].aFrames) split_read(c, done.ep_index);
        else c->reads_empty++;
    }
    return any;
}

static void keep_reads_pending(usb_ctx *c)
{
    int i;

    for (i = 0; i < c->n_event; i++)
        if (!c->busy[i]) xfer_start(c, i, c->ev_read_len);
    for (i = 0; !c->defer_acl && i < c->n_acl; i++)
        if (!c->busy[N_EVENT_RD + i]) xfer_start(c, N_EVENT_RD + i, ACL_BUF);
}

/* ---- hci_ops ------------------------------------------------------------- */

static int op_cmd(void *ctx, unsigned opcode, const void *params, int plen)
{
    usb_ctx *c = ctx;
    struct usb_ctl_request req;
    unsigned char pkt[3 + 255];

    if (plen < 0 || plen > 255) return 0;
    put16(pkt, opcode);
    pkt[2] = (unsigned char)plen;
    if (plen) memcpy(pkt + 3, params, (size_t)plen);
    c->last_cmd_len = 3 + plen < (int)sizeof c->last_cmd ? 3 + plen : (int)sizeof c->last_cmd;
    memcpy(c->last_cmd, pkt, (size_t)c->last_cmd_len);

    memset(&req, 0, sizeof req);
    req.ucr_data = pkt;
    req.ucr_request.bmRequestType = UT_WRITE_CLASS_DEVICE;
    req.ucr_request.bRequest = 0;
    USETW(req.ucr_request.wValue, 0);
    USETW(req.ucr_request.wIndex, c->iface);
    USETW(req.ucr_request.wLength, 3 + plen);
    if (ioctl(c->fd, USB_DO_REQUEST, &req) != 0) {
        log_line("usb: command %#06x: errno %d", opcode, errno);
        if (errno == ENXIO || errno == ENODEV || errno == EIO || errno == EBADF) c->dead = 1;
        return 0;
    }
    return 1;
}

static int op_acl_send(void *ctx, const unsigned char *pkt, int len)
{
    usb_ctx *c = ctx;
    long deadline = now_ms() + 500;

    if (len > ACL_BUF) return 0;
    while (c->busy[c->out_idx]) {
        reap(c);
        if (!c->busy[c->out_idx]) break;
        if (now_ms() >= deadline) {
            /* The write never finished: the chip may take ACL on its other
             * bulk OUT endpoint. Try it once, and say so. */
            if (c->out_idx == X_ACL_OUT && c->out2_open) {
                struct usb_fs_stop st;

                memset(&st, 0, sizeof st);
                st.ep_index = (uint8_t)X_ACL_OUT;
                ioctl(c->fd, USB_FS_STOP, &st);
                c->busy[X_ACL_OUT] = 0;
                c->out_idx = X_ACL_OUT2;
                log_line("usb: ACL out %#x never finished; switching to %#x", c->ep_acl_out, c->ep_acl_out2);
                break;
            }
            log_line("usb: ACL out still busy");
            return 0;
        }
        usleep(500);
    }
    memcpy(c->buf[c->out_idx], pkt, (size_t)len);
    return xfer_start(c, c->out_idx, len);
}

static int op_pump(void *ctx, int timeout_ms)
{
    usb_ctx *c = ctx;
    long deadline = now_ms() + timeout_ms;

    for (;;) {
        int any;

        if (c->dead) return -1;
        keep_reads_pending(c);
        any = reap(c);
        if (c->events.count || c->acl.count) return 1;
        if (any) continue;
        if (now_ms() >= deadline) return 0;
        usleep(1000);
    }
}

static int op_next_event(void *ctx, unsigned char *out, int max)
{
    return ring_get(&((usb_ctx *)ctx)->events, out, max);
}

static int op_next_acl(void *ctx, unsigned char *out, int max)
{
    return ring_get(&((usb_ctx *)ctx)->acl, out, max);
}

static void op_close(void *ctx)
{
    usb_ctx *c = ctx;
    struct usb_fs_uninit un;

    if (c->fd < 0) return;
    memset(&un, 0, sizeof un);
    ioctl(c->fd, USB_FS_UNINIT, &un);
    close(c->fd);
    c->fd = -1;
}

/* Why the controller may not be answering: what the device is, whether
 * anything at all came in, in which state the transfers finished, and the
 * first events the system's own traffic put in front of us. */
static void op_diag(void *ctx)
{
    usb_ctx *c = ctx;
    char hex[3 * 24 + 1];
    unsigned i;
    int k, j;

    if (c->dd_ok)
        log_line("diag: device %04x:%04x class %02x/%02x/%02x, USB %04x, %d endpoint-0 bytes",
                 UGETW(c->dd.idVendor), UGETW(c->dd.idProduct), c->dd.bDeviceClass,
                 c->dd.bDeviceSubClass, c->dd.bDeviceProtocol, UGETW(c->dd.bcdUSB),
                 c->dd.bMaxPacketSize);
    else
        log_line("diag: the device descriptor could not be read");
    log_line("diag: %u reads finished (%u empty or failed); %u events and %u ACL packets seen",
             c->reads_done, c->reads_empty, c->events_seen, c->acl_seen);
    if (c->reads_done) {
        for (k = 0; k < c->first_len && k < 16; k++) snprintf(hex + 3 * k, 4, "%02x ", c->first_bytes[k]);
        if (c->first_len <= 0) hex[0] = '\0';
        log_line("diag: the first read to finish was transfer %d (%s), %d bytes in %d frame(s): %s",
                 c->first_idx, c->first_idx < N_EVENT_RD ? "events" : "ACL in",
                 c->first_len, c->first_frames, hex);
        log_line("diag: using interface %d: events %#x, ACL in %#x, ACL out %#x (%d HCI function(s) in the chip)",
                 c->iface, c->ep_events, c->ep_acl_in, c->ep_acl_out, c->n_functions);
    }
    for (i = 0; i < 48; i++)
        if (c->status_hist[i]) log_line("diag: %u reads ended with USB status %u", c->status_hist[i], i);
    for (j = 0; j < c->n_sample; j++) {
        for (k = 0; k < c->sample_len[j]; k++) snprintf(hex + 3 * k, 4, "%02x ", c->sample[j][k]);
        log_line("diag: event %d: %s", j + 1, hex);
    }
    for (k = 0; k < c->last_cmd_len && k < 24; k++) snprintf(hex + 3 * k, 4, "%02x ", c->last_cmd[k]);
    if (c->last_cmd_len) log_line("diag: last command sent: %s", hex);

    /* Read-only questions about the device: what it calls itself, its whole
     * configuration (every interface and endpoint), and which kernel driver
     * has each interface. This is what shows how this firmware lays the chip
     * out. Nothing here sends anything to it or takes anything from it. */
    {
        struct usb_device_info di;
        struct usb_gen_descriptor gd;
        unsigned char cfg[512];
        char name[64];

        memset(&di, 0, sizeof di);
        if (ioctl(c->fd, USB_GET_DEVICEINFO, &di) == 0)
            log_line("diag: \"%.40s\" by \"%.40s\", bus %u address %u, config %u, speed %u, power %u mA, suspended %u",
                     di.udi_product, di.udi_vendor, di.udi_bus, di.udi_addr, di.udi_config_no,
                     di.udi_speed, di.udi_power, di.udi_suspended);

        memset(&gd, 0, sizeof gd);
        gd.ugd_data = cfg;
        gd.ugd_maxlen = sizeof cfg;
        gd.ugd_config_index = 0xFF;                 /* the current configuration */
        if (ioctl(c->fd, USB_GET_FULL_DESC, &gd) == 0) {
            int total = gd.ugd_actlen < (int)sizeof cfg ? gd.ugd_actlen : (int)sizeof cfg;
            log_line("diag: configuration descriptor, %d bytes", total);
            for (j = 0; j < total; j += 24) {
                char line[3 * 24 + 1];
                int m = total - j < 24 ? total - j : 24;
                for (k = 0; k < m; k++) snprintf(line + 3 * k, 4, "%02x ", cfg[j + k]);
                log_line("diag: cfg[%03d] %s", j, line);
            }
        } else {
            log_line("diag: the configuration descriptor could not be read (errno %d)", errno);
        }

        for (j = 0; j < 6; j++) {
            memset(&gd, 0, sizeof gd);
            memset(name, 0, sizeof name);
            gd.ugd_data = name;
            gd.ugd_maxlen = sizeof name - 1;
            gd.ugd_iface_index = (uint8_t)j;
            if (ioctl(c->fd, USB_GET_IFACE_DRIVER, &gd) == 0)
                log_line("diag: interface %d is held by driver \"%.40s\"", j, name);
        }
    }
}

/* The HCI function and endpoints to use, from the chip's own descriptor: the
 * first function in descriptor order. (The second one is where the system
 * runs the DualSense; the first was silent in every trial.) */
static void choose_endpoints(usb_ctx *c)
{
    struct usb_gen_descriptor gd;
    unsigned char cfg[512];
    hci_function f[HCI_FUNCTIONS_MAX];
    int n = 0, i;

    memset(&gd, 0, sizeof gd);
    gd.ugd_data = cfg;
    gd.ugd_maxlen = sizeof cfg;
    gd.ugd_config_index = 0xFF;                 /* the current configuration */
    if (ioctl(c->fd, USB_GET_FULL_DESC, &gd) == 0)
        n = usb_find_hci_functions(cfg, gd.ugd_actlen < (int)sizeof cfg ? gd.ugd_actlen : (int)sizeof cfg, f);
    c->n_functions = n;
    if (n > 0) {
        for (i = 0; i < n; i++)
            log_line("usb: HCI function %d: interface %d, events %#x (%u bytes), ACL in %#x, ACL out %#x",
                     i, f[i].iface, f[i].ep_events, f[i].mps_events, f[i].ep_acl_in, f[i].ep_acl_out);
        c->iface = f[0].iface;
        c->ep_events = f[0].ep_events;
        c->ep_acl_in = f[0].ep_acl_in;
        c->ep_acl_out = f[0].ep_acl_out;
        for (i = 0; i < f[0].n_other; i++)
            if (!(f[0].other[i] & 0x80)) { c->ep_acl_out2 = f[0].other[i]; break; }
        c->ev_read_len = f[0].mps_events >= 8 && f[0].mps_events <= 64 ? f[0].mps_events : MPS_EVENTS_DEFAULT;
        return;
    }
    log_line("usb: no HCI function found in the descriptor; using the default layout");
    c->iface = 0;
    c->ep_events = EP_EVENTS_DEFAULT;
    c->ep_acl_in = EP_ACL_IN_DEFAULT;
    c->ep_acl_out = EP_ACL_OUT_DEFAULT;
    c->ev_read_len = MPS_EVENTS_DEFAULT;
}

static const hci_ops k_usb_ops = {
    op_cmd, op_acl_send, op_pump, op_next_event, op_next_acl, op_close, op_diag,
};

/* Does this open node carry an HCI function (a Bluetooth chip)? */
static int node_is_bluetooth(int fd)
{
    struct usb_gen_descriptor gd;
    unsigned char cfg[512];
    hci_function f[HCI_FUNCTIONS_MAX];

    memset(&gd, 0, sizeof gd);
    gd.ugd_data = cfg;
    gd.ugd_maxlen = sizeof cfg;
    gd.ugd_config_index = 0xFF;
    if (ioctl(fd, USB_GET_FULL_DESC, &gd) != 0) return 0;
    return usb_find_hci_functions(cfg, gd.ugd_actlen < (int)sizeof cfg ? gd.ugd_actlen : (int)sizeof cfg, f) > 0;
}

/* Opens the chip: at its usual node, or wherever a device with an HCI
 * function is found (other console models may number it differently).
 * Returns the fd, with g_node set, or -1. */
static int open_chip(void)
{
    int bus, unit, fd;

    fd = open(NODE, O_RDWR);
    if (fd >= 0 && node_is_bluetooth(fd)) {
        snprintf(g_node, sizeof g_node, "%s", NODE);
        return fd;
    }
    if (fd >= 0) {
        log_line("usb: %s is not a Bluetooth chip here, looking elsewhere", NODE);
        close(fd);
    } else {
        log_line("usb: open %s: errno %d; looking elsewhere", NODE, errno);
    }
    for (bus = 0; bus < 8; bus++)
        for (unit = 1; unit < 16; unit++) {
            snprintf(g_node, sizeof g_node, "/dev/ugen%d.%d", bus, unit);
            if (strcmp(g_node, NODE) == 0 || access(g_node, F_OK) != 0) continue;
            fd = open(g_node, O_RDWR);
            if (fd < 0) continue;
            if (node_is_bluetooth(fd)) {
                log_line("usb: Bluetooth chip found at %s", g_node);
                return fd;
            }
            close(fd);
        }
    g_node[0] = '\0';
    log_line("usb: no Bluetooth chip found on any device node");
    return -1;
}

const char *hci_usb_node(void) { return g_node; }

int hci_usb_open(hci_t *out)
{
    usb_ctx *c = &g_ctx;
    struct usb_fs_init init;
    int i;

    memset(c, 0, sizeof *c);
    c->fd = open_chip();
    if (c->fd < 0) return 0;

    c->dd_ok = ioctl(c->fd, USB_GET_DEVICE_DESC, &c->dd) == 0;
    if (c->dd_ok)
        log_line("usb: %s is %04x:%04x", g_node, UGETW(c->dd.idVendor), UGETW(c->dd.idProduct));
    choose_endpoints(c);
    evstream_init(&c->es);

    for (i = 0; i < N_XFER; i++) {
        c->bufp[i][0] = c->buf[i];
        c->lenp[i][0] = ACL_BUF;
        c->ep[i].ppBuffer = c->bufp[i];
        c->ep[i].pLength = c->lenp[i];
        c->ep[i].nFrames = 1;
        c->ep[i].flags = USB_FS_FLAG_SINGLE_SHORT_OK;
    }
    /* A bulk OUT transfer that is a multiple of the packet size must end
     * with a zero-length packet. */
    c->ep[X_ACL_OUT].flags = USB_FS_FLAG_FORCE_SHORT;
    c->ep[X_ACL_OUT2].flags = USB_FS_FLAG_FORCE_SHORT;
    c->out_idx = X_ACL_OUT;

    memset(&init, 0, sizeof init);
    init.pEndpoints = c->ep;
    init.ep_index_max = N_XFER;
    if (ioctl(c->fd, USB_FS_INIT, &init) != 0) {
        log_line("usb: init: errno %d", errno);
        op_close(c);
        return 0;
    }

    /* The OUT transfer first: if the kernel's budget runs out, it must not
     * be the one left without a transfer. */
    if (!xfer_open(c, X_ACL_OUT, c->ep_acl_out, ACL_BUF)) {
        op_close(c);
        return 0;
    }
    /* The spare OUT is opened only if it is there; its absence is no failure. */
    if (c->ep_acl_out2) c->out2_open = xfer_open(c, X_ACL_OUT2, c->ep_acl_out2, ACL_BUF);
    for (c->n_event = 0; c->n_event < N_EVENT_RD; c->n_event++)
        if (!xfer_open(c, c->n_event, c->ep_events, c->ev_read_len)) break;
    for (c->n_acl = 0; c->n_acl < N_ACL_RD; c->n_acl++)
        if (!xfer_open(c, N_EVENT_RD + c->n_acl, c->ep_acl_in, ACL_BUF)) break;
    if (!c->n_event || !c->n_acl) {
        op_close(c);
        return 0;
    }

    log_line("usb: controller open beside the system: %d event reads, %d ACL reads",
             c->n_event, c->n_acl);
    out->ops = &k_usb_ops;
    out->ctx = c;
    return 1;
}

/* Build 10A: descriptor inventory only; no HCI traffic or USB transfers. */
void hci_usb_inventory(void)
{
    int bus, unit, found = 0;
    log_line("BT10A: descriptor-only inventory starting");
    for (bus = 0; bus < 8; bus++) {
        for (unit = 1; unit < 16; unit++) {
            char node[32];
            unsigned char cfg[1024];
            struct usb_gen_descriptor gd;
            struct usb_device_descriptor dd;
            hci_function f[HCI_FUNCTIONS_MAX];
            int fd, n, i;
            snprintf(node, sizeof node, "/dev/ugen%d.%d", bus, unit);
            if (access(node, F_OK) != 0) continue;
            fd = open(node, O_RDONLY);
            if (fd < 0) {
                log_line("BT10A: %s read-only open failed: %d", node, errno);
                continue;
            }
            memset(&gd, 0, sizeof gd);
            gd.ugd_data = cfg;
            gd.ugd_maxlen = sizeof cfg;
            gd.ugd_config_index = 0xFF;
            if (ioctl(fd, USB_GET_FULL_DESC, &gd) != 0) {
                log_line("BT10A: %s descriptor failed: %d", node, errno);
                close(fd);
                continue;
            }
            n = usb_find_hci_functions(cfg, gd.ugd_actlen < (int)sizeof cfg ? gd.ugd_actlen : (int)sizeof cfg, f);
            if (n > 0) {
                found++;
                memset(&dd, 0, sizeof dd);
                if (ioctl(fd, USB_GET_DEVICE_DESC, &dd) == 0)
                    log_line("BT10A: %s VID=%04x PID=%04x functions=%d", node, UGETW(dd.idVendor), UGETW(dd.idProduct), n);
                else
                    log_line("BT10A: %s functions=%d (device descriptor unavailable)", node, n);
                for (i = 0; i < n; i++)
                    log_line("BT10A: function=%d iface=%d events=%02x mps=%u ACL_IN=%02x ACL_OUT=%02x", i, f[i].iface, f[i].ep_events, f[i].mps_events, f[i].ep_acl_in, f[i].ep_acl_out);
            }
            close(fd);
        }
    }
    log_line("BT10A: inventory finished; HCI devices=%d; no HCI commands sent", found);
}

/* Bounded command completion wait. Do not retry state-changing commands. */
static int scan_cmd(usb_ctx *c, unsigned op, const unsigned char *params, int len)
{
    unsigned char ev[HCI_PKT_MAX];
    long end;
    int n;
    if (!op_cmd(c, op, params, len)) return 0;
    end = now_ms() + 1500;
    while (now_ms() < end && !c->dead) {
        reap(c);
        while ((n = ring_get(&c->events, ev, sizeof ev)) > 0) {
            if (n >= 6 && ev[0] == 0x0e && ev[3] == (op & 255) && ev[4] == (op >> 8)) {
                log_line("BT10D: opcode=%04x status=%u", op, (unsigned)ev[5]);
                return ev[5] == 0;
            }
        }
        keep_reads_pending(c); usleep(1000);
    }
    log_line("BT10D: opcode=%04x completion missing", op);
    return 0;
}

/* Bounded read-only ATT discovery, default MTU 23. */
static int gatt_services(usb_ctx *c, unsigned handle, unsigned *lo, unsigned *hi)
{
    unsigned start=1;
    int count=0, found=0, round;
    const unsigned char uuid[16]={0xd0,0x7f,0xdf,0x09,0x8f,0x11,0x8f,0x82,0xad,0x49,0xfe,0x89,0xbe,0xe9,0x7d,0xab};
    for (round=0; round<16 && start<=0xffff && !c->dead; round++) {
        unsigned char req[15], pkt[HCI_PKT_MAX];
        long end;
        int got=0, n;
        put16(req,handle & 0x0fff); put16(req+2,11);
        put16(req+4,7); put16(req+6,4);
        req[8]=0x10; put16(req+9,start); put16(req+11,0xffff); put16(req+13,0x2800);
        log_line("BT10F3: ATT service request start=%04x",start);
        log_line("BT10F3: TX %02x %02x %02x %02x %02x %02x %02x %02x %02x %02x %02x %02x %02x %02x %02x",req[0],req[1],req[2],req[3],req[4],req[5],req[6],req[7],req[8],req[9],req[10],req[11],req[12],req[13],req[14]);
        if (!op_acl_send(c,req,sizeof req)) break;
        end=now_ms()+8000;
        while (now_ms()<end && !c->dead && !got) {
            reap(c);
            {
                unsigned char ev[HCI_PKT_MAX];
                int en;
                while ((en=ring_get(&c->events,ev,sizeof ev))>0) {
                    if (en>=3 && ev[0]==0x13) {
                        int j;
                        for (j=0;j<ev[2] && 3+4*j+4<=en;j++) {
                            unsigned eh=le16(ev+3+4*j)&0xfff;
                            if (eh==handle || c->completion_trace<24) {
                                c->completion_trace++;
                                log_line("BT10F42: HCI completed handle=%04x count=%u target=%d",eh,le16(ev+5+4*j),eh==handle);
                            }
                        }
                    }
                }
            }
            while ((n=ring_get(&c->acl,pkt,sizeof pkt))>0) {
                int len, size, off;
                unsigned last=0;
                if (n>=4 && (le16(pkt)&0xfff)==handle)
                    log_line("BT10F3: target ACL RX n=%d flags=%04x declared=%u",n,le16(pkt),le16(pkt+2));
                if (n<9 || (le16(pkt)&0xfff)!=handle || ((le16(pkt)>>12)&3)==1 || le16(pkt+6)!=4) continue;
                len=le16(pkt+4);
                if (len<1 || len>23 || n!=len+8 || le16(pkt+2)!=(unsigned int)(len+4)) continue;
                log_line("BT10F3: ATT RX opcode=%02x length=%d",pkt[8],len);
                if (pkt[8]==1 && len==5 && pkt[9]==0x10) {
                    log_line("BT10F3: ATT error=%02x services=%d Nintendo=%d",pkt[12],count,found);
                    return pkt[12]==0x0a && found;
                }
                if (pkt[8]!=0x11 || len<2) continue;
                size=pkt[9];
                if ((size!=6 && size!=20) || len<=2 || (len-2)%size) return 0;
                for (off=10; off+size<=n; off+=size) {
                    unsigned first=le16(pkt+off), finish=le16(pkt+off+2);
                    if (first<start || finish<first || (last && first<=last)) return 0;
                    last=finish; count++;
                    log_line("BT10F3: service %04x-%04x UUID bytes=%d",first,finish,size-4);
                    if (size==20 && !memcmp(pkt+off+4,uuid,16)) {
                        found=1; *lo=first; *hi=finish; log_line("BT10F44: Nintendo service verified; proceeding directly to characteristics");
                        return 1;
                    }
                }
                start=last+1; got=1; break;
            }
            keep_reads_pending(c); usleep(1000);
        }
        if (!got) { log_line("BT10F3: ATT response timeout"); return 0; }
    }
    log_line("BT10F3: services=%d Nintendo=%d",count,found);
    return found && start>0xffff;
}


/* Read-only characteristic declarations and attribute UUID enumeration. */
static int gatt_attributes(usb_ctx *c, unsigned handle, unsigned lo, unsigned hi, int info)
{
    unsigned start=lo;
    int count=0, round;
    for (round=0; round<64 && start<=hi && !c->dead; round++) {
        unsigned char req[15], pkt[HCI_PKT_MAX];
        int plen=info?5:7, n, got=0;
        long end;
        put16(req,handle&0xfff); put16(req+2,plen+4);
        put16(req+4,plen); put16(req+6,4);
        req[8]=info?0x04:0x08; put16(req+9,start); put16(req+11,hi);
        if (!info) put16(req+13,0x2803);
        log_line("BT10F4: %s request %04x-%04x",info?"attribute":"characteristic",start,hi);
        if (!op_acl_send(c,req,plen+8)) return 0;
        end=now_ms()+8000;
        while (now_ms()<end && !c->dead && !got) {
            unsigned char ev[HCI_PKT_MAX];
            reap(c);
            while ((n=ring_get(&c->events,ev,sizeof ev))>0) {
                if (n>=6 && ev[0]==0x05 && ev[2]==0 && (le16(ev+3)&0xfff)==handle) {
                    log_line("BT10F44: target disconnected during discovery reason=%02x",ev[5]);
                    return 0;
                }
            }
            while ((n=ring_get(&c->acl,pkt,sizeof pkt))>0) {
                int len,size,off;
                unsigned last=0;
                if (n<9 || (le16(pkt)&0xfff)!=handle || ((le16(pkt)>>12)&3)==1 || le16(pkt+6)!=4) continue;
                len=le16(pkt+4);
                if (len<1 || len>23 || n!=len+8 || le16(pkt+2)!=(unsigned)(len+4)) continue;
                if (pkt[8]==1 && len==5 && pkt[9]==req[8]) {
                    log_line("BT10F4: %s end error=%02x count=%d",info?"attribute":"characteristic",pkt[12],count);
                    return pkt[12]==0x0a && count>0;
                }
                if (pkt[8]!=(info?0x05:0x09) || len<2) continue;
                if (info) { if (pkt[9]!=1 && pkt[9]!=2) return 0; size=pkt[9]==1?4:18; }
                else { size=pkt[9]; if (size!=7 && size!=21) return 0; }
                if (len<=2 || (len-2)%size) return 0;
                for (off=10; off+size<=n; off+=size) {
                    unsigned h=le16(pkt+off);
                    int u=info?2:5, j;
                    char hex[33];
                    if (h<start || h>hi || (last && h<=last)) return 0;
                    for (j=0;j<size-u;j++) { unsigned b=pkt[off+size-1-j]; const char *digits="0123456789abcdef"; hex[2*j]=digits[b>>4]; hex[2*j+1]=digits[b&15]; }
                    hex[2*j]=0;
                    if (info) log_line("BT10F4: attribute handle=%04x UUID=%s",h,hex);
                    else log_line("BT10F4: characteristic declaration=%04x value=%04x properties=%02x UUID=%s",h,le16(pkt+off+3),pkt[off+2],hex);
                    last=h; count++;
                }
                start=last+1; got=1; break;
            }
            keep_reads_pending(c); usleep(1000);
        }
        if (!got) { log_line("BT10F4: discovery timeout"); return 0; }
    }
    log_line("BT10F4: %s count=%d",info?"attribute":"characteristic",count);
    return count>0 && start>hi;
}
static int gatt_probe(usb_ctx *c, unsigned handle)
{
    unsigned lo=0, hi=0;
    if (!gatt_services(c,handle,&lo,&hi) || !lo || hi<lo) return 0;
    if (!gatt_attributes(c,handle,lo,hi,0)) return 0;
    if (!gatt_attributes(c,handle,lo,hi,1)) return 0;
    log_line("BT10F4: Nintendo characteristic and attribute discovery complete");
    return 1;
}

static int scan_discover(usb_ctx *c, int connect)
{
    const unsigned char params[] = {0, 0x60, 0, 0x30, 0, 0, 0};
    const unsigned char enable[] = {1, 1}, disable[] = {0, 0};
    unsigned char ev[HCI_PKT_MAX];
    int n, reports = 0, stopped, found = 0;
    const unsigned char target[] = {0xfa,0x8e,0x68,0xab,0xa9,0x3c};
    long end;
    if (!scan_cmd(c, 0x200b, params, sizeof params)) return 0;
    if (scan_cmd(c, 0x200c, enable, sizeof enable)) {
        log_line("BT10D: passive LE scan started for 30 seconds");
        end = now_ms() + 30000;
        while (now_ms() < end && !c->dead) {
            reap(c);
            while ((n = ring_get(&c->events, ev, sizeof ev)) > 0) {
                int off = 4, j;
                if (n < 4 || ev[0] != 0x3e || ev[2] != 2) {
                    if (n>=3) log_line("BT10F43: scan other event=%02x byte2=%02x len=%d",(unsigned)ev[0],(unsigned)ev[2],n);
                    continue;
                }
                for (j = 0; j < ev[3] && off + 10 <= n; j++) {
                    int k, dl = ev[off+8];
                    char hex[63], name[32] = {0};
                    if (dl > 31 || off + 10 + dl > n) break;
                    for (k = 0; k < dl; k++) snprintf(hex+2*k, 3, "%02x", ev[off+9+k]);
                    hex[2*dl] = 0;
                    for (k = 0; k < dl;) {
                        int l = ev[off+9+k], t, a;
                        if (!l || k+l >= dl) break;
                        t = ev[off+10+k];
                        if (t == 8 || t == 9) {
                            for (a = 0; a < l-1 && a < 31; a++) {
                                unsigned char ch = ev[off+11+k+a];
                                name[a] = ch >= 32 && ch < 127 ? (char)ch : '.';
                            }
                            name[a] = 0;
                        }
                        k += l+1;
                    }
                    if (reports < 100) log_line("BT10D: ADV %02x:%02x:%02x:%02x:%02x:%02x type=%u RSSI=%d name=%s data=%s", ev[off+7],ev[off+6],ev[off+5],ev[off+4],ev[off+3],ev[off+2],ev[off+1],(int)(int8_t)ev[off+9+dl],name,hex);
                    if (ev[off] == 0 && ev[off+1] == 0 && !memcmp(ev+off+2,target,6) && dl >= 14 && !memcmp(ev+off+9,"\x02\x01\x06\x1b\xff\x53\x05\x01\x00\x03\x7e\x05\x69\x20",14)) found = 1;
                    reports++; off += 10+dl;
                }
            }
            if (connect && found) break;
            keep_reads_pending(c); usleep(1000);
        }
    }
    /* Even if enable completion was lost, attempt to disable scanning. */
    stopped = scan_cmd(c, 0x200c, disable, sizeof disable);
    log_line("BT10D: reports=%d stop_confirmed=%d", reports, stopped);
    if (!connect) return stopped && reports > 0;
    if (!stopped || !found) { log_line("BT10E: target not verified or scan stop failed"); return 0; }
    {
        unsigned char cp[25] = {0x60,0,0x30,0,0,0,0,0,0,0,0,0,0,0x06,0,0x0c,0,0,0,0xc8,0,0,0,0,0};
        int accepted = 0, retry = 0;
        const unsigned delays[] = {300,800,1500};
        memcpy(cp+6,target,6);
        log_line("BT10E: connecting to verified Nintendo target");
retry_create:
        log_line("BT10F41: create attempt=%d",retry+1);
        if (!op_cmd(c,0x200d,cp,sizeof cp)) return 0;
        end = now_ms()+10000;
        while (now_ms()<end && !c->dead) {
            reap(c);
            while ((n=ring_get(&c->events,ev,sizeof ev))>0) {
                if (n>=1) {
                    char raw[193];
                    int k, limit=n<64?n:64;
                    for (k=0;k<limit;k++) snprintf(raw+3*k,4,"%02x ",ev[k]);
                    log_line("BT10F41: connection event n=%d raw=%s",n,raw);
                }
                if (n>=6 && ev[0]==0x0f && ev[4]==0x0d && ev[5]==0x20) {
                    log_line("BT10E: create status=%u",ev[2]);
                    if (ev[2] == 0x0c && !accepted && connect >= 2 && retry < 3) {
                        long wait_end;
                        int cancelled = 0, ended = 0;
                        log_line("BT10E5: explicitly requested shared LE cancellation");
                        if (!op_cmd(c,0x200e,NULL,0)) return 0;
                        wait_end = now_ms()+2000;
                        while (now_ms()<wait_end && !c->dead) {
                            reap(c);
                            while ((n=ring_get(&c->events,ev,sizeof ev))>0) {
                                if (n>=6 && ev[0]==0x0e && le16(ev+3)==0x200e) {
                                    log_line("BT10E5: cancel status=%u",ev[5]);
                                    if (ev[5]) return 0;
                                    cancelled=1;
                                }
                                if (n>=4 && ev[0]==0x3e && (ev[2]==1 || ev[2]==0x0a) && ev[3]==2) ended=1;
                            }
                            if (cancelled && ended) break;
                            keep_reads_pending(c); usleep(1000);
                        }
                        log_line("BT10E5: cancel confirmed=%d terminal event=%d",cancelled,ended);
                        if (!cancelled || !ended) return 0;
                        wait_end=now_ms()+delays[retry++];
                        while (now_ms()<wait_end && !c->dead) {
                            reap(c); keep_reads_pending(c); usleep(1000);
                        }
                        if (c->dead) return 0;
                        goto retry_create;
                    }
                    if (ev[2]) return 0;
                    accepted=1;
                }
                if (n>=14 && ev[0]==0x3e && (ev[2]==1 || ev[2]==0x0a) && ev[3]==0 && ev[6]==0 && ev[7]==0 && !memcmp(ev+8,target,6)) {
                    unsigned handle=le16(ev+4)&0xfff;
                    unsigned char disc[3];
                    int gatt_ok=1;
                    log_line("BT10E: connected target handle=%04x",handle);
                    if (connect == 3) {
                        c->defer_acl=0;
                        log_line("BT10F43: enabling %d ACL reads for verified target",c->n_acl);
                        keep_reads_pending(c);
                        gatt_ok=gatt_probe(c,handle);
                    }
                    put16(disc,handle); disc[2]=0x13;
                    /* Release only the verified target connection. */
                    if (!op_cmd(c,0x0406,disc,3)) return 0;
                    end=now_ms()+3000;
                    while (now_ms()<end && !c->dead) {
                        reap(c);
                        while ((n=ring_get(&c->events,ev,sizeof ev))>0) {
                            if (n>=6 && ev[0]==5 && ev[2]==0 && (le16(ev+3)&0xfff)==handle) {
                                log_line("BT10E: target disconnected cleanly"); return gatt_ok;
                            }
                        }
                        keep_reads_pending(c); usleep(1000);
                    }
                    log_line("BT10E: target disconnect unconfirmed; restart PS5"); return 0;
                }
            }
            keep_reads_pending(c); usleep(1000);
        }
        log_line("BT10E: connection unconfirmed accepted=%d; restart PS5",accepted);
        /* Do not cancel an unverified shared-controller procedure. */
        return 0;
    }
}

/* Save exact Classic scan state; never guess a default. */
static int read_classic_scan(usb_ctx *c)
{
    unsigned char ev[HCI_PKT_MAX];
    long end;
    int n;
    if (!op_cmd(c, 0x0c19, NULL, 0)) return -1;
    end = now_ms()+1500;
    while (now_ms()<end && !c->dead) {
        reap(c);
        while ((n=ring_get(&c->events,ev,sizeof ev))>0) {
            if (n>=7 && ev[0]==0x0e && le16(ev+3)==0x0c19) {
                if (ev[5] || ev[6]>3) return -1;
                return ev[6];
            }
        }
        keep_reads_pending(c); usleep(1000);
    }
    return -1;
}

static int paused_connect(usb_ctx *c)
{
    int saved=read_classic_scan(c), result=0, restored, actual;
    unsigned char off=0, original;
    log_line("BT10E4: original Classic scan=%d",saved);
    if (saved<0) return 0;
    if (!saved) return scan_discover(c,1);
    original=(unsigned char)saved;
    if (scan_cmd(c,0x0c1a,&off,1) && read_classic_scan(c)==0) {
        log_line("BT10E4: Classic scan suspended and verified");
        result=scan_discover(c,1);
    } else log_line("BT10E4: pause unconfirmed; skipping connection");
    /* Restore even when the pause completion was lost. */
    restored=scan_cmd(c,0x0c1a,&original,1);
    actual=read_classic_scan(c);
    if (actual!=saved && !c->dead) {
        restored=scan_cmd(c,0x0c1a,&original,1);
        actual=read_classic_scan(c);
    }
    log_line("BT10E4: restore completion=%d expected=%d actual=%d",restored,saved,actual);
    if (actual!=saved) log_line("BT10E4: WARNING restore unverified; restart PS5");
    return result && actual==saved;
}

/* Read-only capability diagnostics; bounded waits and opcode matching. */
static int capability_probe(usb_ctx *c)
{
    const unsigned ops[] = {0x2003, 0x201c, 0x1002, 0x2002};
    unsigned char ev[HCI_PKT_MAX];
    unsigned i;
    int successes = 0;
    for (i = 0; i < sizeof ops / sizeof ops[0] && !c->dead; i++) {
        int attempt, matched = 0;
        for (attempt = 0; attempt < 3 && !matched && !c->dead; attempt++) {
            long end;
            int n;
            keep_reads_pending(c);
            log_line("BT10E1: opcode=%04x attempt=%d", ops[i], attempt+1);
            if (!op_cmd(c, ops[i], NULL, 0)) break;
            end = now_ms()+1500;
            while (now_ms()<end && !c->dead && !matched) {
                reap(c);
                while ((n=ring_get(&c->events,ev,sizeof ev))>0) {
                    int j;
                    if (n<6 || ev[0]!=0x0e || le16(ev+3)!=ops[i]) continue;
                    log_line("BT10E1: opcode=%04x status=%u length=%d",ops[i],(unsigned)ev[5],n);
                    for (j=0;j<n;j+=16) {
                        char hex[49];
                        int k, count=n-j<16?n-j:16;
                        for(k=0;k<count;k++) snprintf(hex+3*k,4,"%02x ",ev[j+k]);
                        log_line("BT10E1: opcode=%04x offset=%d %s",ops[i],j,hex);
                    }
                    matched=1;
                    if (!ev[5]) successes++;
                    break;
                }
                keep_reads_pending(c); usleep(1000);
            }
        }
        if (!matched) log_line("BT10E1: opcode=%04x completion missing",ops[i]);
    }
    log_line("BT10E1: successful commands=%d/4",successes);
    return successes==4;
}

/* 10C: bounded read-only HCI command test; no host stack or ACL writes. */
int hci_usb_probe(int function, int route)
{
    usb_ctx *c = &g_ctx;
    struct usb_fs_init init;
    struct usb_device_descriptor dd;
    struct usb_gen_descriptor gd;
    hci_function f[HCI_FUNCTIONS_MAX];
    unsigned char cfg[1024], ev[HCI_PKT_MAX];
    int i, n, initialized = 0, result = 0, attempt;
    if (function != 0 || (route != 1 && route != 2 && route != 3 && route != 4 && route != 5 && route != 6)) return 0;
    memset(c, 0, sizeof *c);
    c->fd = open(NODE, O_RDWR);
    if (c->fd < 0) return 0;
    memset(&gd, 0, sizeof gd);
    gd.ugd_data = cfg; gd.ugd_maxlen = sizeof cfg; gd.ugd_config_index = 0xff;
    if (ioctl(c->fd, USB_GET_DEVICE_DESC, &dd) != 0 ||
        UGETW(dd.idVendor) != 0x0e8d || UGETW(dd.idProduct) != 0x3605 ||
        ioctl(c->fd, USB_GET_FULL_DESC, &gd) != 0) goto finish;
    n = usb_find_hci_functions(cfg, gd.ugd_actlen < (int)sizeof cfg ? gd.ugd_actlen : (int)sizeof cfg, f);
    if (n < 1 || f[0].iface != 0 || f[0].ep_events != 0x81 || f[0].ep_acl_in != 0x82) goto finish;
    c->iface = 0; c->ev_read_len = 260;
    if (ACL_BUF < 260) goto finish;
    evstream_init(&c->es);
    for (i = 0; i < N_XFER; i++) {
        c->bufp[i][0] = c->buf[i]; c->lenp[i][0] = ACL_BUF;
        c->ep[i].ppBuffer = c->bufp[i]; c->ep[i].pLength = c->lenp[i];
        c->ep[i].nFrames = 1; c->ep[i].flags = USB_FS_FLAG_SINGLE_SHORT_OK;
    }
    memset(&init, 0, sizeof init); init.pEndpoints = c->ep; init.ep_index_max = route == 6 ? N_XFER : N_EVENT_RD;
    if (ioctl(c->fd, USB_FS_INIT, &init) != 0) goto finish;
    initialized = 1;
    if (route == 6) {
        /* Inspect actual interface-0 alternate-0 endpoint descriptors. */
        int off=0, iface=-1, alt=-1, matched=0;
        int cfg_len=gd.ugd_actlen < (int)sizeof cfg ? gd.ugd_actlen : (int)sizeof cfg;
        c->ep_acl_in=f[0].ep_acl_in;
        while (off+2<=cfg_len) {
            unsigned char *d=cfg+off;
            int len=d[0];
            if (len<2 || off+len>cfg_len) break;
            if (d[1]==4 && len>=9) { iface=d[2]; alt=d[3]; }
            if (d[1]==5 && len>=7) {
                log_line("BT10F3: iface=%d alt=%d endpoint=%02x type=%u mps=%u",iface,alt,(unsigned)d[2],(unsigned)(d[3]&3),le16(d+4));
                if (iface==0 && alt==0 && d[2]==0x02 && (d[3]&3)==2) matched=1;
            }
            off+=len;
        }
        if (!matched) { log_line("BT10F3: no verified bulk OUT 02; aborting GATT test"); goto finish; }
        c->ep_acl_out=0x02;
        c->out_idx=X_ACL_OUT;
        c->ep[X_ACL_OUT].flags=USB_FS_FLAG_FORCE_SHORT;
        if (!xfer_open(c,X_ACL_OUT,c->ep_acl_out,ACL_BUF)) goto finish;
    }
    for (i = 0; i < N_EVENT_RD; i++) {
        if (!xfer_open(c, i, 0x81, 260)) break;
        c->n_event++;
    }
    if (route == 6) {
        c->defer_acl=1;
        for (i=0;i<N_ACL_RD;i++) {
            if (!xfer_open(c,N_EVENT_RD+i,c->ep_acl_in,ACL_BUF)) break;
            c->n_acl++;
        }
        if (!c->n_acl) goto finish;
        log_line("BT10F43: event reads=%d ACL reads deferred=%d OUT=%02x",c->n_event,c->n_acl,c->ep_acl_out);
    } else log_line("BT10C: opened %d event reads; no ACL reads or writes", c->n_event);
    if (!c->n_event) goto finish;
    keep_reads_pending(c);
    for (attempt = 0; attempt < 3 && !c->dead; attempt++) {
        long deadline;
        if (!op_cmd(c, 0x1005, NULL, 0)) break;
        log_line("BT10C: Read Buffer Size attempt=%d", attempt + 1);
        deadline = now_ms() + 1500;
        while (now_ms() < deadline && !c->dead) {
            reap(c);
            while ((n = ring_get(&c->events, ev, sizeof ev)) > 0) {
                if (n >= 6 && ev[0] == 0x0e && ev[3] == 5 && ev[4] == 0x10) {
                    log_line("BT10C: matching completion status=%u length=%d", (unsigned)ev[5], n);
                    result = ev[5] == 0;
                    if (result && route == 6) result = scan_discover(c, 3);
                    else if (result && route == 5) result = scan_discover(c, 2);
                    else if (result && route == 4) result = capability_probe(c);
                    else if (result && route == 3) result = paused_connect(c);
                    else if (result && route == 2) result = scan_discover(c, 0);
                    goto finish;
                }
            }
            keep_reads_pending(c); usleep(1000);
        }
    }
finish:
    log_line("BT10F42: ACL summary ok=%u empty_or_failed=%u packets=%u tails=%u",c->acl_read_ok,c->acl_read_bad,c->acl_seen,c->acl_tail);
    log_line("BT10C: result=%d reads=%u events=%u", result, c->reads_done, c->events_seen);
    if (initialized) {
        for (i = 0; i < N_XFER; i++) if (c->busy[i]) {
            struct usb_fs_stop st;
            memset(&st, 0, sizeof st); st.ep_index = (uint8_t)i;
            ioctl(c->fd, USB_FS_STOP, &st);
        }
        op_close(c);
    } else { close(c->fd); c->fd = -1; }
    return result;
}
