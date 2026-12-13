extern void hci_diag_transport(int,int);
extern int hci_diag_clean(void);
extern void hci_diag_options(int delay,int cont,int retries,int steps);
#include "web.h"
#include "hci_usb.h"
#include "usb_pads.h"
#include "ps5_vpad.h"
#include "log.h"
#include "util.h"

#include <sys/socket.h>
#include <sys/types.h>
#include <netinet/in.h>
#include <arpa/inet.h>

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define WEB_CLIENTS     8
#define REQ_MAX         8192
#define T_REQUEST       3000    /* ms for a client to send its request */
#define LOG_TAIL       131072
extern void hci_diag_config(int,int,int,int,int,int);

extern const unsigned char web_page_html[];
extern const unsigned int web_page_html_len;

typedef struct {
    int fd;
    int local;                          /* the peer is on the local network */
    long t_start;
    int len;
    char buf[REQ_MAX + 1];
} client;

struct web {
    web_cfg cfg;
    int fd;
    client c[WEB_CLIENTS];
};

static int g_allow_any_peer;            /* tests only */

/* ---- helpers ------------------------------------------------------------- */

static void set_nonblock(int fd)
{
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
}

/* Sends all of it, giving up on a client too slow to take it. */
static void send_all(int fd, const char *p, size_t n)
{
    long deadline = now_ms() + 1000;

    while (n > 0) {
        ssize_t k = send(fd, p, n, 0);
        if (k > 0) {
            p += k;
            n -= (size_t)k;
        } else if (k < 0 && (errno == EAGAIN || errno == EWOULDBLOCK) && now_ms() < deadline) {
            usleep(1000);
        } else {
            return;
        }
    }
}

static void respond(int fd, int code, const char *type, const char *body, size_t len)
{
    char head[256];
    const char *msg = code == 200 ? "OK" : code == 400 ? "Bad Request" : code == 403 ? "Forbidden" : code == 404 ? "Not Found" : code == 409 ? "Conflict" : code == 429 ? "Too Many Requests" : "Error";
    int n = snprintf(head, sizeof head,
                     "HTTP/1.1 %d %s\r\nContent-Type: %s\r\nContent-Length: %u\r\n"
                     "Cache-Control: no-store\r\nX-Content-Type-Options: nosniff\r\n"
                     "Connection: close\r\n\r\n",
                     code, msg, type, (unsigned)len);
    send_all(fd, head, (size_t)n);
    send_all(fd, body, len);
}

static void respond_text(int fd, int code, const char *text)
{
    respond(fd, code, "application/json", text, strlen(text));
}

/* The value of a header, name compared without regard to case. */
static int header(const char *req, const char *name, char *out, size_t max)
{
    size_t nl = strlen(name);
    const char *p = strstr(req, "\r\n");

    while (p && p[2] != '\r') {
        const char *line = p + 2, *end = strstr(line, "\r\n");
        if (!end) return 0;
        if ((size_t)(end - line) > nl && line[nl] == ':' && strncasecmp(line, name, nl) == 0) {
            const char *v = line + nl + 1;
            size_t k = 0;
            while (*v == ' ') v++;
            while (v < end && k + 1 < max) out[k++] = *v++;
            out[k] = '\0';
            return 1;
        }
        p = end;
    }
    return 0;
}

/* A Host that is an IPv4 address (or localhost), with an optional port: not
 * a name. A web page on the Internet cannot make a browser use one to reach
 * the console (DNS rebinding hands the browser the console's address under
 * the attacker's name, and the name is what arrives here). */
static int host_is_literal(const char *h)
{
    unsigned a, b, c, d;
    char tail;
    int n;

    if (strncmp(h, "localhost", 9) == 0 && (h[9] == '\0' || h[9] == ':')) return 1;
    n = sscanf(h, "%3u.%3u.%3u.%3u%c", &a, &b, &c, &d, &tail);
    if (n == 4) return a < 256 && b < 256 && c < 256 && d < 256;
    return n == 5 && tail == ':' && a < 256 && b < 256 && c < 256 && d < 256;
}

/* Loopback or a private range: the page is for the local network only. */
static int peer_is_local(const struct sockaddr_in *sin)
{
    uint32_t a = ntohl(sin->sin_addr.s_addr);

    return (a >> 24) == 127 || (a >> 24) == 10 || (a >> 20) == 0xAC1 ||
           (a >> 16) == 0xC0A8 || (a >> 16) == 0xA9FE;
}

static int parse_addr(const char *s, unsigned char a[6])
{
    unsigned v[6];
    int i;

    if (sscanf(s, "%2x:%2x:%2x:%2x:%2x:%2x", &v[0], &v[1], &v[2], &v[3], &v[4], &v[5]) != 6)
        return 0;
    for (i = 0; i < 6; i++) a[5 - i] = (unsigned char)v[i];   /* shown MSB first */
    return 1;
}

static void fmt_addr(char *out, const unsigned char *a)
{
    snprintf(out, 18, "%02X:%02X:%02X:%02X:%02X:%02X", a[5], a[4], a[3], a[2], a[1], a[0]);
}

/* ---- API --------------------------------------------------------------------- */

#define FOUND_LIST_MAX 8                /* devices listed in the state */

/* Copies `s` into out as JSON string content: quotes, backslashes and
 * control characters are dropped, so nothing can break the document. */
static void json_text(char *out, size_t max, const char *s)
{
    size_t n = 0;

    for (; s && *s && n + 1 < max; s++)
        if ((unsigned char)*s >= 0x20 && *s != '"' && *s != '\\') out[n++] = *s;
    out[n] = '\0';
}

static void api_state(web_t *w, int fd)
{
    static const struct { uint32_t bit; const char *name; } names[] = {
        { PAD_CROSS, "cross" }, { PAD_CIRCLE, "circle" }, { PAD_SQUARE, "square" },
        { PAD_TRIANGLE, "triangle" }, { PAD_L1, "l1" }, { PAD_R1, "r1" }, { PAD_L2, "l2" },
        { PAD_R2, "r2" }, { PAD_L3, "l3" }, { PAD_R3, "r3" }, { PAD_UP, "up" },
        { PAD_DOWN, "down" }, { PAD_LEFT, "left" }, { PAD_RIGHT, "right" },
        { PAD_OPTIONS, "options" }, { PAD_CREATE, "create" }, { PAD_PS, "ps" },
        { PAD_TOUCHPAD, "touchpad" },
    };
    host_t *h = *w->cfg.host;
    char out[8192], a[18];
    size_t n = 0;
    int i, first = 1;

#define PUT(...) do { int k_ = snprintf(out + n, sizeof out - n, __VA_ARGS__); \
                      if (k_ > 0) n += (size_t)k_ < sizeof out - n ? (size_t)k_ : sizeof out - n - 1; } while (0)

    {
        static const char *const bt[] = { "trying", "ok", "failed" };
        char reason[200], combo[100];
        uint32_t pb = 0;
        int perr = 0, readable = w->cfg.physical ? w->cfg.physical(&pb, &perr) : 0;
        int st = *w->cfg.bt_state;
        size_t b;
        int fb = 1;

        json_text(reason, sizeof reason, w->cfg.bt_reason);
        json_text(combo, sizeof combo, w->cfg.combo_text);
        PUT("{\"version\":\"%s\",\"running\":%s,\"pairing\":%d,\"bluetooth\":\"%s\","
            "\"reason\":\"%s\",\"combo\":\"%s\",\"physical\":{\"readable\":%s,\"error\":\"%08x\",\"buttons\":[",
            w->cfg.version, h ? "true" : "false", h ? host_pairing_left(h) : 0,
            bt[st >= 0 && st <= 2 ? st : 0], reason, combo, readable ? "true" : "false",
            (unsigned)perr);
        for (b = 0; readable && b < sizeof names / sizeof names[0]; b++)
            if (pb & names[b].bit) {
                PUT("%s\"%s\"", fb ? "" : ",", names[b].name);
                fb = 0;
            }
        PUT("]},\"pads\":[");
    }
    for (i = 0; h && i < HOST_MAX_PADS; i++) {
        pad_info info;
        pad_state st;
        size_t b;
        int fb = 1;
        long reports = 0, other = 0;
        int rid = 0, rid_other = 0;
        char name[sizeof info.name];
        pad_state raw;
        if (!host_pad_get(h, i, &info, &st)) continue;
        fmt_addr(a, info.addr);
        host_pad_stats(h, i, &reports, &rid, &other, &rid_other);
        raw = st;
        if (w->cfg.remap_apply) w->cfg.remap_apply(i, &st);
        json_text(name, sizeof name, info.name);
        PUT("%s{\"slot\":%d,\"profile\":\"%s\",\"name\":\"%s\",\"vid\":\"%04x\",\"pid\":\"%04x\",\"addr\":\"%s\","
            "\"vpad\":\"%s\",\"probe\":\"%s\",\"reports\":%ld,\"rid\":\"%02x\",\"other\":%ld,\"rid_other\":\"%02x\","
            "\"battery\":%d,\"charging\":%s,\"lx\":%u,\"ly\":%u,\"rx\":%u,\"ry\":%u,\"l2\":%u,\"r2\":%u,"
            "\"buttons\":[",
            first ? "" : ",", i + 1, info.profile, name, info.vid, info.pid, a,
            w->cfg.vpad_state ? w->cfg.vpad_state(i) : "", w->cfg.probe_status ? w->cfg.probe_status(i) : "",
            reports, rid, other, rid_other,
            st.has_battery ? st.battery_pct : -1, st.charging ? "true" : "false",
            st.lx, st.ly, st.rx, st.ry, st.l2, st.r2);
        for (b = 0; b < sizeof names / sizeof names[0]; b++)
            if (st.buttons & names[b].bit) {
                PUT("%s\"%s\"", fb ? "" : ",", names[b].name);
                fb = 0;
            }
        PUT("],\"raw\":[");
        for (b = 0, fb = 1; b < sizeof names / sizeof names[0]; b++)
            if (raw.buttons & names[b].bit) {
                PUT("%s\"%s\"", fb ? "" : ",", names[b].name);
                fb = 0;
            }
        PUT("]}");
        first = 0;
    }
    for (i = 0; w->cfg.wired && i < WEB_MAX_SLOTS; i++) {
        web_wired u;
        pad_state raw;
        size_t b;
        int fb = 1;
        if (!w->cfg.wired(i, &u)) break;
        if (!u.live) continue;
        raw = u.st;
        if (w->cfg.remap_apply) w->cfg.remap_apply(u.slot, &u.st);
        PUT("%s{\"slot\":%d,\"profile\":\"%s\",\"vid\":\"%04x\",\"pid\":\"%04x\",\"addr\":\"%s\","
            "\"usb\":true,\"vpad\":\"%s\",\"probe\":\"%s\",\"reports\":%ld,\"rid\":\"20\","
            "\"battery\":%d,\"charging\":%s,\"lx\":%u,\"ly\":%u,\"rx\":%u,\"ry\":%u,"
            "\"l2\":%u,\"r2\":%u,\"buttons\":[",
            first ? "" : ",", u.slot + 1, u.name[0] ? u.name : "Xbox (USB)", u.vid, u.pid, u.node,
            w->cfg.vpad_state ? w->cfg.vpad_state(u.slot) : "", w->cfg.probe_status ? w->cfg.probe_status(u.slot) : "",
            u.reports,
            u.st.has_battery ? u.st.battery_pct : -1, u.st.charging ? "true" : "false",
            u.st.lx, u.st.ly, u.st.rx, u.st.ry, u.st.l2, u.st.r2);
        for (b = 0; b < sizeof names / sizeof names[0]; b++)
            if (u.st.buttons & names[b].bit) {
                PUT("%s\"%s\"", fb ? "" : ",", names[b].name);
                fb = 0;
            }
        PUT("],\"raw\":[");
        for (b = 0, fb = 1; b < sizeof names / sizeof names[0]; b++)
            if (raw.buttons & names[b].bit) {
                PUT("%s\"%s\"", fb ? "" : ",", names[b].name);
                fb = 0;
            }
        PUT("]}");
        first = 0;
    }
    PUT("],\"wired\":[");
    first = 1;
    for (i = 0; w->cfg.wired && i < WEB_MAX_SLOTS; i++) {
        web_wired u;
        if (!w->cfg.wired(i, &u)) break;
        PUT("%s{\"node\":\"%s\",\"vid\":\"%04x\",\"pid\":\"%04x\",\"name\":\"%s\",\"kind\":\"%s\",\"slot\":%d,"
            "\"state\":\"%s\",\"reports\":%ld}",
            first ? "" : ",", u.node, u.vid, u.pid, u.name, u.kind ? u.kind : "", u.slot + 1, u.state, u.reports);
        first = 0;
    }
    PUT("],\"paired\":[");
    first = 1;
    for (i = 0; h && i < host_paired_count(h); i++) {
        host_paired_info p;
        char name[sizeof p.name];
        if (!host_paired_get(h, i, &p)) break;
        fmt_addr(a, p.addr);
        json_text(name, sizeof name, p.name);
        PUT("%s{\"addr\":\"%s\",\"name\":\"%s\",\"vid\":\"%04x\",\"pid\":\"%04x\",\"le\":%s,\"connected\":%s}",
            first ? "" : ",", a, name, p.vid, p.pid, p.le ? "true" : "false",
            p.connected ? "true" : "false");
        first = 0;
    }
    PUT("],\"found\":[");
    first = 1;
    for (i = 0; h && i < FOUND_LIST_MAX; i++) {
        static const char *const block[] = { "", "dualsense", "console" };
        host_found_info f;
        char name[sizeof f.name];
        if (!host_found_get(h, i, &f)) break;
        fmt_addr(a, f.addr);
        json_text(name, sizeof name, f.name);
        PUT("%s{\"addr\":\"%s\",\"name\":\"%s\",\"le\":%s,\"rssi\":%d,\"pending\":%s,"
            "\"block\":\"%s\",\"paired\":%s}",
            first ? "" : ",", a, name, f.le ? "true" : "false", f.rssi,
            f.name_pending ? "true" : "false",
            block[f.block >= 0 && f.block <= 2 ? f.block : 0], f.paired ? "true" : "false");
        first = 0;
    }
    PUT("],\"pick\":");
    {
        static const char *const state[] = { "", "checking", "pairing", "done", "failed" };
        static const char *const why[] = { "", "no_answer", "collision", "dualsense", "failed", "refused" };
        host_pick_info k;
        char name[sizeof k.name];
        if (h && host_pick_get(h, &k)) {
            fmt_addr(a, k.addr);
            json_text(name, sizeof name, k.name);
            PUT("{\"addr\":\"%s\",\"name\":\"%s\",\"state\":\"%s\",\"why\":\"%s\",\"tries\":%d}",
                a, name, state[k.state >= 0 && k.state <= 4 ? k.state : 0],
                why[k.why >= 0 && k.why <= 5 ? k.why : 0], k.tries);
        } else {
            PUT("null");
        }
    }
    PUT("}");
#undef PUT
    respond(fd, 200, "application/json", out, n);
}

/* The end of the log, as plain text with anything unprintable dropped. */
static void api_log(web_t *w, int fd)
{
    static char buf[LOG_TAIL];
    FILE *f = fopen(w->cfg.log_path, "rb");
    size_t n = 0, i;
    long size;

    if (!f) {
        respond(fd, 200, "text/plain; charset=utf-8", "", 0);
        return;
    }
    fseek(f, 0, SEEK_END);
    size = ftell(f);
    fseek(f, size > LOG_TAIL ? size - LOG_TAIL : 0, SEEK_SET);
    n = fread(buf, 1, sizeof buf, f);
    fclose(f);
    for (i = 0; i < n; i++)
        if ((unsigned char)buf[i] < 0x20 && buf[i] != '\n') buf[i] = ' ';
    respond(fd, 200, "text/plain; charset=utf-8", buf, n);
}

static void handle(web_t *w, int fd, char *req)
{
    char method[8], path[256], hostname[64], custom[8];
    host_t *h = *w->cfg.host;

    if (sscanf(req, "%7s %255s", method, path) != 2) {
        respond_text(fd, 400, "{\"error\":\"bad request\"}");
        return;
    }
    if (!header(req, "Host", hostname, sizeof hostname) || !host_is_literal(hostname)) {
        respond_text(fd, 400, "{\"error\":\"host\"}");
        return;
    }
    if (strcmp(method, "GET") == 0 && (strcmp(path, "/") == 0 || strncmp(path, "/?", 2) == 0 ||
                                       strncmp(path, "/index.html", 11) == 0)) {       /* any query ignored */
        respond(fd, 200, "text/html; charset=utf-8", (const char *)web_page_html, web_page_html_len);
        return;
    }
    if (strcmp(method, "GET") == 0 && strcmp(path, "/bt") == 0) {
        static const char page[] = "<!doctype html><meta name=\"viewport\" content=\"width=device-width,initial-scale=1\"><style>body{font:16px system-ui;padding:16px;max-width:650px;margin:auto}label{display:block;margin:12px 0}button,select{padding:10px;margin:4px}pre{white-space:pre-wrap}</style><h2>Build 10F.7 Diagnostic Suite</h2><p>Shared Bluetooth may disrupt native controller reconnection. Keep native controllers connected. Restart if cleanup fails. Tests are synchronous; wait for completion.</p><label>MTU <select id=\"mtu\"><option>23</option><option>64</option><option>128</option><option selected>185</option><option>247</option><option>512</option></select></label><label>ACL reads <select id=\"reads\"><option>4</option><option selected>8</option><option>16</option></select></label><label>ATT timeout <select id=\"timeout\"><option>3</option><option>5</option><option selected>8</option><option>15</option><option>30</option></select></label><label>Capture seconds <select id=\"capture\"><option>5</option><option>15</option><option selected>30</option></select></label><label><input type=\"checkbox\" id=\"common\" checked>Common input</label><label><input type=\"checkbox\" id=\"response\" checked>Command response</label><label><input type=\"checkbox\" id=\"pro\" checked>Pro input</label><label><input type=\"checkbox\" id=\"commands\" checked>Initialization commands</label><label><input type=\"checkbox\" id=\"verbose\">Verbose target ACL (large logs)</label><label>Command delay ms <select id=\"delay\"><option>0</option><option selected>250</option><option>500</option><option>1000</option></select></label><label>Command 16 / flash / LED / feature retries <select id=\"retry\"><option>0</option><option selected>1</option><option>2</option></select></label><label><input type=\"checkbox\" id=\"cont\" checked>Experimental: early Pro subscription and continue after missing command ACK</label><label>Initialization method <select id=\"method\"><option value=\"8192\">BlueZ (experimental)</option><option value=\"0\" selected>Nintendo</option></select></label><label>Command mask (4095=extended sequence; 127=original; 128=start write, 256=connection vibration, 512=calibration reads, 1024=common rate, 2048=vibration data, 4096=repeat initialization) <input id=\"steps\" type=\"number\" min=\"0\" max=\"8191\" value=\"4095\"></label><label>Test type <select id=\"test\"><option value=\"1\">Minimal CCCD read</option><option value=\"2\">Descriptor discovery</option><option value=\"3\">Primary service discovery (first page)</option><option value=\"4\">Characteristic discovery (first page)</option><option value=\"0\">Full initialization / capture</option></select></label><label>Settling delay ms <select id=\"settle\"><option>0</option><option>250</option><option>500</option><option selected>1000</option><option>2000</option><option>5000</option></select></label><p>MTU 23 skips negotiation in transport-only tests. Full initialization requires a larger MTU.</p><button onclick=\"matrix()\">Run transport comparison</button><button onclick=\"stop=true\">Stop after current test</button><button onclick=\"run(6)\">Run selected tests</button><button onclick=\"run(1)\">HCI test</button><button onclick=\"run(2)\">Scan LE</button><button onclick=\"run(4)\">Capabilities</button><button onclick=\"run(5)\">Connection only</button><p><a href=\"/api/log\">View logs</a></p><pre id=\"out\"></pre><script>const e=id=>document.getElementById(id);async function run(r){if(r>=5&&!confirm('Allow shared BLE cancellation and possible native controller disruption?'))return;let b=document.querySelectorAll('button');b.forEach(x=>x.disabled=true);e('out').textContent='Running; wait for completion';let mask=+e('common').checked+2*e('response').checked+4*e('pro').checked+8*e('commands').checked;try{let q=r===6?'/api/bt_diag?mtu='+e('mtu').value+'&reads='+e('reads').value+'&timeout='+e('timeout').value+'&capture='+e('capture').value+'&mask='+mask+'&verbose='+Number(e('verbose').checked)+'&delay='+e('delay').value+'&retry='+e('retry').value+'&cont='+Number(e('cont').checked)+'&steps='+(Number(e('steps').value)+Number(e('method').value))+'&test='+e('test').value+'&settle='+e('settle').value:'/api/bt_probe?function=0&route='+r;let x=await fetch(q,{method:'POST',headers:{'X-AnyPad':'1'}});e('out').textContent=await x.text()}catch(x){e('out').textContent=String(x)}finally{b.forEach(x=>x.disabled=false)}}let stop=false;async function matrix(){if(!confirm('Run up to six separate BLE connections? Native controller disruption possible. Stop if cleanup is not confirmed.'))return;stop=false;let buttons=document.querySelectorAll('button');buttons.forEach(x=>{if(!x.textContent.startsWith('Stop'))x.disabled=true});e('out').textContent='';try{for(let [m,r,s] of [[23,4,0],[23,8,1000],[185,4,500],[185,8,1000],[185,16,2000],[512,8,1000]]){if(stop)break;e('out').textContent+='\\nMTU '+m+' reads '+r+' delay '+s+' ... ';let q='/api/bt_diag?mtu='+m+'&reads='+r+'&timeout=8&capture=5&mask=0&verbose=1&delay=250&retry=0&cont=0&steps=0&test=1&settle='+s;let x=await fetch(q,{method:'POST',headers:{'X-AnyPad':'1'}});let j=await x.json();e('out').textContent+=JSON.stringify(j);if(!j.clean)break;await new Promise(resolve=>setTimeout(resolve,2000));}}catch(x){e('out').textContent+=String(x)}finally{buttons.forEach(x=>x.disabled=false)}}</script>";
        respond(fd, 200, "text/html; charset=utf-8", page, sizeof page - 1);
        return;
    }
    if (strcmp(method, "GET") == 0 &&
        strcmp(path, "/motion") == 0) {
        static const char page[] = "<!doctype html>\n<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">\n<title>AnyACE Motion</title>\n<style>\nbody {\n    font:16px system-ui;\n    background:#15171b;\n    color:#eee;\n    padding:16px;\n}\npre {\n    white-space:pre-wrap;\n    background:#252830;\n    padding:12px;\n    border-radius:8px;\n}\nbutton {\n    padding:12px;\n    margin:4px;\n}\nsvg {\n    width:100%;\n    max-width:300px;\n}\n</style>\n\n<h2>AnyACE Motion Diagnostics</h2>\n<p>Build 8E - Live motion mapping</p>\n\n<button id=\"toggle\">Pause</button>\n<button id=\"save\">Save samples</button>\n\n<button id=\"original\">Original (8D)</button>\n<button id=\"corrected\">Experimental (8E)</button>\n<p id=\"mapping\">Reading mapping...</p>\n<pre id=\"data\">Waiting...</pre>\n\n<svg viewBox=\"0 0 300 120\">\n<g id=\"pad\">\n<rect x=\"55\" y=\"30\" width=\"190\" height=\"60\"\n      rx=\"25\" fill=\"#777\"/>\n<circle cx=\"95\" cy=\"60\" r=\"15\" fill=\"#222\"/>\n<circle cx=\"205\" cy=\"60\" r=\"15\" fill=\"#222\"/>\n</g>\n</svg>\n\n<p>Visualization uses raw accelerometer tilt only, independent of mapping.</p>\n<p>API source is the selected user's controller.\nNative or virtual identity is not yet verified.</p>\n\n<script>\nlet running = true;\nlet busy = false;\nlet rows = [];\n\nconst el = id => document.getElementById(id);\n\nasync function setMapping(mode) {\n    el('original').disabled = el('corrected').disabled = true;\n    try {\n        const r = await fetch('/api/motion/mapping?mode=' + mode, {\n            method:'POST', headers:{'X-AnyPad':'1'}\n        });\n        if (!r.ok) throw Error(r.status);\n        el('mapping').textContent = 'Requested: ' + (mode ? 'Experimental' : 'Original') + ' (resume to verify)';\n    } catch(e) {\n        el('mapping').textContent = 'Mapping change failed: ' + e;\n    } finally {\n        el('original').disabled = el('corrected').disabled = false;\n    }\n}\nel('original').onclick = () => setMapping(0);\nel('corrected').onclick = () => setMapping(1);\n\nel('toggle').onclick = () => {\n    running = !running;\n    el('toggle').textContent =\n        running ? 'Pause' : 'Resume';\n};\n\nel('save').onclick = () => {\n    const a = document.createElement('a');\n    a.href = URL.createObjectURL(\n        new Blob(\n            [JSON.stringify(rows, null, 2)],\n            {type:'application/json'}\n        )\n    );\n    a.download = 'motion-samples.json';\n    a.click();\n    setTimeout(\n        () => URL.revokeObjectURL(a.href), 1000\n    );\n};\n\nconst fmt = a =>\n    a.map(x => x.toFixed(3)).join('  ');\n\nasync function tick() {\n    if (!running || busy) return;\n    busy = true;\n\n    try {\n        let r = await fetch('/api/motion', {\n            cache:'no-store'\n        });\n\n        if (!r.ok) throw Error(r.status);\n\n        let d = await r.json();\n        el('mapping').textContent = 'Selected: ' + (d.mapping ? 'Experimental' : 'Original') +\n            ' | Last sent: ' + (d.sentMapping < 0 ? 'none' : d.sentMapping ? 'Experimental' : 'Original');\n\n        rows.push({\n            time:Date.now(),\n            ...d\n        });\n\n        if (rows.length > 6000) rows.shift();\n\n        el('data').textContent =\n            (d.valid ?\n                'SWITCH 2 PRO - SLOT ' + d.slot +\n                '\\n\\nRaw accel: ' + d.rawA +\n                '\\nRaw gyro: ' + d.rawG +\n                '\\n\\nSent accel (g): ' + fmt(d.sentA) +\n                '\\nSent gyro (deg/s): ' + fmt(d.sentG)\n                : 'No fresh Switch 2 data'\n            ) +\n            '\\n\\nPS5 API READBACK\\n' +\n            (d.apiConnected ?\n                'Connected' : 'Unavailable'\n            ) +\n            ' (rc ' + d.apiRc + ')' +\n            (d.apiConnected ?\n                '\\nAccel (g): ' + fmt(d.apiA) +\n                '\\nGyro (deg/s): ' + fmt(d.apiG)\n                : ''\n            );\n\n        if (d.valid) {\n            let angle = Math.atan2(\n                d.rawA[0], d.rawA[2]\n            ) * 180 / Math.PI;\n\n            el('pad').setAttribute(\n                'transform',\n                'rotate(' + angle + ' 150 60)'\n            );\n        }\n    } catch(e) {\n        el('data').textContent =\n            'Read failed: ' + e;\n    } finally {\n        busy = false;\n    }\n}\n\nsetInterval(tick, 200);\ntick();\n</script>\n";
        respond(fd, 200,
                "text/html; charset=utf-8",
                page, sizeof page - 1);
        return;
    }

    if (strcmp(method, "GET") == 0 &&
        strcmp(path, "/api/motion") == 0) {
        char body[2048];
        int n = vpad_motion_json(body, sizeof body);

        if (n < 0 || (size_t)n >= sizeof body)
            respond_text(fd, 400, "{}");
        else
            respond(fd, 200, "application/json",
                    body, (size_t)n);
        return;
    }

    if (strcmp(method, "GET") == 0 && strcmp(path, "/rumble") == 0) {
        static const char page[] = "<!doctype html><meta name=\"viewport\" content=\"width=device-width,initial-scale=1\"><title>AnyACE Rumble</title><style>body{font:18px system-ui;background:#15171b;color:white;padding:16px}button{padding:16px;margin:5px}pre{white-space:pre-wrap}</style><h2>Build 9A - USB rumble</h2><p>30% amplitude, one second. First connected Switch 2 Pro only.</p><button onclick=\"test(1)\">Left</button><button onclick=\"test(2)\">Right</button><button onclick=\"test(3)\">Both</button><button onclick=\"test(0)\">Stop</button><pre id=\"msg\"></pre><pre id=\"status\"></pre><script>async function test(m){try{let r=await fetch('/api/rumble?mode='+m,{method:'POST',headers:{'X-AnyPad':'1'}});document.getElementById('msg').textContent=await r.text()}catch(e){document.getElementById('msg').textContent=String(e)}}async function tick(){try{let r=await fetch('/api/rumble',{cache:'no-store'});document.getElementById('status').textContent=JSON.stringify(await r.json(),null,2)}catch(e){document.getElementById('status').textContent=String(e)}}setInterval(tick,500);tick()</script>";
        respond(fd, 200, "text/html; charset=utf-8", page, sizeof page - 1);
        return;
    }
    if (strcmp(method, "GET") == 0 && strcmp(path, "/api/rumble") == 0) {
        char body[256];
        usb_rumble_status(body, sizeof body);
        respond_text(fd, 200, body);
        return;
    }
    if (strncmp(path, "/api/", 5) != 0) {
        respond_text(fd, 404, "{\"error\":\"not found\"}");
        return;
    }

    /* Anything that changes something must carry a header only this page
     * sends: a browser will not add it to a request made by another site
     * without asking us first, and we never agree. */
    if (strcmp(method, "POST") == 0 &&
        (!header(req, "X-AnyPad", custom, sizeof custom) || strcmp(custom, "1") != 0)) {
        respond_text(fd, 403, "{\"error\":\"forbidden\"}");
        return;
    }
    if (strcmp(method,"POST")==0 && strncmp(path,"/api/bt_diag?",13)==0) {
        int m,r,t,c,k,v,d,y,b,z,test,settle; char extra;
        if(sscanf(path,"/api/bt_diag?mtu=%d&reads=%d&timeout=%d&capture=%d&mask=%d&verbose=%d&delay=%d&retry=%d&cont=%d&steps=%d&test=%d&settle=%d%c",&m,&r,&t,&c,&k,&v,&d,&y,&b,&z,&test,&settle,&extra)!=12 || test<0 || test>4 || settle<0 || settle>5000 || (!test && m<66 && (k&8)) || d<0 || d>1000 || y<0 || y>2 || b<0 || b>1 || z<0 || z>16383 || m<23 || m>512 || (r!=4 && r!=8 && r!=16) || t<3 || t>30 || c<5 || c>30 || k<0 || k>15 || v<0 || v>1 || ((k&8) && !(k&2))) {
            respond_text(fd,400,"{\"error\":\"invalid settings; commands require response subscription\"}");return;
        }
        hci_diag_transport(test,settle);
        hci_diag_config(m,r,t,c,k,v);
        hci_diag_options(d,b,y,z);
        log_line("BT10F62: delay=%d retries=%d continue=%d steps=%d",d,y,b,z);
        log_line("BT10F7: SESSION START mtu=%d reads=%d timeout=%d capture=%d mask=%d verbose=%d",m,r,t,c,k,v);
        int ok=hci_usb_probe(0,6);
        log_line("BT10F7: SESSION END result=%d",ok);
        int clean=hci_diag_clean();
        hci_diag_transport(0,0);
        hci_diag_config(185,8,8,15,14,0);
        hci_diag_options(250,1,1,127);
        char result[96]; snprintf(result,sizeof result,"{\"response\":%s,\"clean\":%s}",ok?"true":"false",clean?"true":"false");
        respond_text(fd,200,result);return;
    }
    if (strcmp(method, "POST") == 0 && strncmp(path, "/api/bt_probe?function=", sizeof "/api/bt_probe?function=" - 1) == 0) {
        int function, route;
        char extra;
        if (sscanf(path, "/api/bt_probe?function=%d&route=%d%c", &function, &route, &extra) != 2 || function != 0 || (route != 1 && route != 2 && route != 3 && route != 4 && route != 5 && route != 6)) {
            respond_text(fd, 400, "{\"error\":\"invalid probe\"}");
            return;
        }
        int ok = hci_usb_probe(function, route);
        respond_text(fd, 200, ok ? "{\"response\":true}" : "{\"response\":false}");
        return;
    }
    if (strcmp(method, "POST") == 0 && strncmp(path, "/api/rumble?mode=", 17) == 0 &&
        strlen(path) == 18 && path[17] >= '0' && path[17] <= '3') {
        int ok = usb_rumble_test(path[17] - '0');
        respond_text(fd, ok ? 200 : 400, ok ? "{\"queued\":true}" : "{\"error\":\"no ready controller\"}");
        return;
    }
    if (strcmp(method, "POST") == 0 &&
        (strcmp(path, "/api/motion/mapping?mode=0") == 0 ||
         strcmp(path, "/api/motion/mapping?mode=1") == 0)) {
        vpad_motion_mapping(path[strlen(path)-1] == '1');
        respond_text(fd, 200, "{\"ok\":true}");
        return;
    }
    if (strcmp(method, "GET") == 0 && strcmp(path, "/api/state") == 0) {
        api_state(w, fd);
    } else if (strcmp(method, "GET") == 0 && strcmp(path, "/api/log") == 0) {
        api_log(w, fd);
    } else if (strcmp(method, "POST") == 0 && strcmp(path, "/api/log/clear") == 0) {
        /* Emptied in place: the logger appends, so it carries on after this. */
        FILE *f = fopen(w->cfg.log_path, "w");
        if (f) fclose(f);
        log_line("log cleared from the page");
        respond_text(fd, f ? 200 : 500, f ? "{\"ok\":true}" : "{\"error\":\"log\"}");
    } else if (strcmp(method, "POST") == 0 && strcmp(path, "/api/pair") == 0 && h) {
        host_pair(h, 60);
        log_line("web: pairing search started");
        respond_text(fd, 200, "{\"ok\":true}");
    } else if (strcmp(method, "POST") == 0 && strncmp(path, "/api/pair?addr=", 15) == 0 && h) {
        /* The user picked a found pad; force=1 after confirming a warning. */
        unsigned char a[6];
        int r, force = strstr(path + 15, "&force=1") != NULL;
        if (!parse_addr(path + 15, a)) {
            respond_text(fd, 400, "{\"error\":\"address\"}");
        } else if ((r = host_pair_addr(h, a, force)) == HOST_PAIR_STARTED) {
            respond_text(fd, 200, "{\"ok\":true}");
        } else if (r == HOST_PAIR_BLOCKED) {
            respond_text(fd, 409, "{\"error\":\"blocked\"}");
        } else if (r == HOST_PAIR_BUSY) {
            respond_text(fd, 409, "{\"error\":\"busy\"}");
        } else {
            respond_text(fd, 404, "{\"error\":\"not found\"}");
        }
    } else if (strcmp(method, "POST") == 0 && strncmp(path, "/api/forget?addr=", 17) == 0 && h) {
        unsigned char a[6];
        if (!parse_addr(path + 17, a)) respond_text(fd, 400, "{\"error\":\"address\"}");
        else if (!host_forget(h, a)) respond_text(fd, 404, "{\"error\":\"not paired\"}");
        else respond_text(fd, 200, "{\"ok\":true}");
    } else if (strcmp(method, "POST") == 0 && strncmp(path, "/api/ps?slot=", 13) == 0) {
        int n = atoi(path + 13);
        if (n < 1 || n > WEB_MAX_SLOTS) respond_text(fd, 400, "{\"error\":\"slot\"}");
        else if (!w->cfg.press_ps || !w->cfg.press_ps(n - 1)) respond_text(fd, 404, "{\"error\":\"no pad\"}");
        else respond_text(fd, 200, "{\"ok\":true}");
    } else if (strcmp(method, "POST") == 0 && strncmp(path, "/api/disconnect?slot=", 21) == 0 && h) {
        int n = atoi(path + 21);
        if (n < 1 || n > HOST_MAX_PADS) respond_text(fd, 400, "{\"error\":\"slot\"}");
        else if (!host_disconnect(h, n - 1)) respond_text(fd, 404, "{\"error\":\"no pad\"}");
        else respond_text(fd, 200, "{\"ok\":true}");
    } else if (strcmp(method, "POST") == 0 && strncmp(path, "/api/probe?slot=", 16) == 0) {
        int n = atoi(path + 16);
        if (n < 1 || n > WEB_MAX_SLOTS) respond_text(fd, 400, "{\"error\":\"slot\"}");
        else if (!w->cfg.probe || !w->cfg.probe(n - 1)) respond_text(fd, 404, "{\"error\":\"no pad or no such call\"}");
        else respond_text(fd, 200, "{\"ok\":true}");
    } else if (strcmp(method, "POST") == 0 && strncmp(path, "/api/rumble?slot=", 17) == 0) {
        int n = atoi(path + 17);
        if (n < 1 || n > WEB_MAX_SLOTS) respond_text(fd, 400, "{\"error\":\"slot\"}");
        else if (!w->cfg.rumble || !w->cfg.rumble(n - 1)) respond_text(fd, 404, "{\"error\":\"no pad\"}");
        else respond_text(fd, 200, "{\"ok\":true}");
    } else if (strcmp(method, "GET") == 0 && strcmp(path, "/api/settings") == 0) {
        char body[1024];
        if (!w->cfg.settings_get || !w->cfg.settings_get(body, sizeof body)) respond_text(fd, 404, "{\"error\":\"no settings\"}");
        else respond_text(fd, 200, body);
    } else if (strcmp(method, "POST") == 0 && strncmp(path, "/api/settings?", 14) == 0) {
        if (!w->cfg.settings_set || !w->cfg.settings_set(path + 14)) respond_text(fd, 400, "{\"error\":\"settings\"}");
        else respond_text(fd, 200, "{\"ok\":true}");
    } else if (strcmp(method, "GET") == 0 && strncmp(path, "/api/remap?slot=", 16) == 0) {
        int n = atoi(path + 16);
        char q[512], body[600];
        if (n < 1 || n > WEB_MAX_SLOTS) respond_text(fd, 400, "{\"error\":\"slot\"}");
        else if (!w->cfg.remap_get || !w->cfg.remap_get(n - 1, q, sizeof q)) respond_text(fd, 404, "{\"error\":\"no pad\"}");
        else {
            snprintf(body, sizeof body, "{\"slot\":%d,\"map\":\"%s\"}", n, q);
            respond_text(fd, 200, body);
        }
    } else if (strcmp(method, "POST") == 0 && strncmp(path, "/api/remap?slot=", 16) == 0) {
        /* ...&map=<one-line form>; "" or "m=" alone means the identity. */
        int n = atoi(path + 16);
        const char *m = strstr(path + 16, "&map=");
        if (n < 1 || n > WEB_MAX_SLOTS || !m) respond_text(fd, 400, "{\"error\":\"slot\"}");
        else if (!w->cfg.remap_set || !w->cfg.remap_set(n - 1, m + 5)) respond_text(fd, 400, "{\"error\":\"map\"}");
        else respond_text(fd, 200, "{\"ok\":true}");
    } else if (strcmp(method, "POST") == 0 && strncmp(path, "/api/bind?slot=", 15) == 0) {
        int n = atoi(path + 15), r;
        if (n < 1 || n > WEB_MAX_SLOTS) respond_text(fd, 400, "{\"error\":\"slot\"}");
        else if (!w->cfg.rebind || !(r = w->cfg.rebind(n - 1))) respond_text(fd, 404, "{\"error\":\"nothing to retry\"}");
        else respond_text(fd, 200, r == 1 ? "{\"ok\":true,\"bound\":true}" : "{\"ok\":true,\"bound\":false}");
    } else if (strcmp(method, "POST") == 0 && strcmp(path, "/api/retry") == 0) {
        if (*w->cfg.bt_state == WEB_BT_FAILED) {
            log_line("web: Bluetooth retry requested");
            *w->cfg.retry = 1;
            respond_text(fd, 200, "{\"ok\":true}");
        } else {
            respond_text(fd, 400, "{\"error\":\"not failed\"}");
        }
    } else if (strcmp(method, "POST") == 0 && strcmp(path, "/api/stop") == 0) {
        log_line("web: stop requested");
        *w->cfg.stop = 1;
        respond_text(fd, 200, "{\"ok\":true}");
    } else {
        respond_text(fd, 404, "{\"error\":\"not found\"}");
    }
}

/* ---- serving ------------------------------------------------------------------- */

web_t *web_start(const web_cfg *cfg, int port)
{
    struct sockaddr_in sin;
    web_t *w;
    int one = 1, i;

    w = calloc(1, sizeof *w);
    if (!w) return NULL;
    w->cfg = *cfg;
    for (i = 0; i < WEB_CLIENTS; i++) w->c[i].fd = -1;

    w->fd = socket(AF_INET, SOCK_STREAM, 0);
    if (w->fd < 0) {
        free(w);
        return NULL;
    }
    setsockopt(w->fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    memset(&sin, 0, sizeof sin);
    sin.sin_family = AF_INET;
    sin.sin_port = htons((uint16_t)port);
    sin.sin_addr.s_addr = htonl(INADDR_ANY);
    if (bind(w->fd, (struct sockaddr *)&sin, sizeof sin) != 0 || listen(w->fd, 4) != 0) {
        log_line("web: port %d not available (errno %d), no web page", port, errno);
        close(w->fd);
        free(w);
        return NULL;
    }
    set_nonblock(w->fd);
    log_line("web: listening on port %d", port);
    return w;
}

void web_poll(web_t *w)
{
    long now = now_ms();
    int i;

    if (!w) return;
    for (;;) {                          /* new connections */
        struct sockaddr_in peer;
        socklen_t plen = sizeof peer;
        int fd = accept(w->fd, (struct sockaddr *)&peer, &plen), slot = -1;
        if (fd < 0) break;
        if (plen < sizeof peer || (!g_allow_any_peer && !peer_is_local(&peer))) {
            close(fd);                  /* not from the local network */
            continue;
        }
#ifdef SO_NOSIGPIPE
        {
            int one = 1;
            setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
        }
#endif
        set_nonblock(fd);
        for (i = 0; i < WEB_CLIENTS; i++) if (w->c[i].fd < 0) { slot = i; break; }
        if (slot < 0) {
            respond_text(fd, 429, "{\"error\":\"busy\"}");
            close(fd);
            continue;
        }
        w->c[slot].fd = fd;
        w->c[slot].len = 0;
        w->c[slot].t_start = now;
    }

    for (i = 0; i < WEB_CLIENTS; i++) {
        client *c = &w->c[i];
        ssize_t k;

        if (c->fd < 0) continue;
        k = recv(c->fd, c->buf + c->len, (size_t)(REQ_MAX - c->len), 0);
        if (k > 0) c->len += (int)k;
        c->buf[c->len] = '\0';

        if (strstr(c->buf, "\r\n\r\n")) {
            handle(w, c->fd, c->buf);
        } else if (k == 0 || (k < 0 && errno != EAGAIN && errno != EWOULDBLOCK)) {
            /* the client went away */
        } else if (c->len >= REQ_MAX) {
            respond_text(c->fd, 400, "{\"error\":\"too large\"}");
        } else if (now - c->t_start <= T_REQUEST) {
            continue;                   /* still coming */
        }
        close(c->fd);
        c->fd = -1;
    }
}

void web_stop(web_t *w)
{
    int i;

    if (!w) return;
    for (i = 0; i < WEB_CLIENTS; i++) if (w->c[i].fd >= 0) close(w->c[i].fd);
    close(w->fd);
    free(w);
}
