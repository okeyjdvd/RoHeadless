#!/usr/bin/env python3
"""RoHeadless API Server — control headless Roblox clients over HTTP."""

import json
import os
import signal
import subprocess
import threading
import time
from http.server import HTTPServer, BaseHTTPRequestHandler
from pathlib import Path

BIN = "/root/RoHeadless/build/client/roblox"
COOKIE_DIR = Path("/root/cookies")
LOG_DIR = Path("/tmp/rh_logs")
STATE_DIR = Path("/tmp/rh_state")
PID_DIR = STATE_DIR / "pids"

for d in [COOKIE_DIR, LOG_DIR, STATE_DIR, PID_DIR]:
    d.mkdir(parents=True, exist_ok=True)

clients = {}  # id -> {pid, name, place, proc, started}
lock = threading.Lock()
next_id = 1


def launch_client(cookie_file, place_id, seconds=0):
    global next_id
    name = cookie_file.stem
    cookie = cookie_file.read_text().strip()

    # Remove stale lock
    for f in Path("/tmp").glob("boblox-*.lock"):
        f.unlink(missing_ok=True)

    cid = next_id
    next_id += 1
    log = LOG_DIR / f"{cid}_{name}.log"

    with open(log, "w") as lf:
        proc = subprocess.Popen(
            [BIN, "--headless",
             "--place-id", str(place_id),
             "--roblosecurity", cookie,
             "--seconds", str(seconds),
             "--anti-afk",
             "--status-json",
             "--no-gui", "--no-scripts", "--no-physics"],
            stdout=lf, stderr=subprocess.STDOUT
        )

    with lock:
        clients[cid] = {
            "pid": proc.pid,
            "name": name,
            "place": place_id,
            "proc": proc,
            "started": time.time(),
            "log": str(log),
        }
    return cid


def get_client_status(cid):
    info = clients.get(cid)
    if not info:
        return None

    pid = info["pid"]
    alive = info["proc"].poll() is None
    result = {
        "id": cid,
        "name": info["name"],
        "place": info["place"],
        "pid": pid,
        "alive": alive,
        "uptime": int(time.time() - info["started"]),
    }

    if alive:
        try:
            status = Path(f"/proc/{pid}/status").read_text()
            for line in status.splitlines():
                if line.startswith("VmRSS:"):
                    result["rss_kb"] = int(line.split()[1])
                    result["rss_mb"] = result["rss_kb"] // 1024
        except (FileNotFoundError, ValueError):
            pass

        try:
            smaps = Path(f"/proc/{pid}/smaps_rollup").read_text()
            for line in smaps.splitlines():
                if line.startswith("Pss:"):
                    result["pss_kb"] = int(line.split()[1])
                    result["pss_mb"] = result["pss_kb"] // 1024
                    break
        except (FileNotFoundError, ValueError):
            pass

        log_path = Path(info["log"])
        if log_path.exists():
            text = log_path.read_text()
            # Find last @@STATUS line
            for line in reversed(text.splitlines()):
                if line.startswith("@@STATUS "):
                    try:
                        st = json.loads(line[9:])
                        result["state"] = st.get("state", "unknown")
                        result["worldReady"] = st.get("worldReady", False)
                        result["instances"] = st.get("instances", 0)
                        result["players"] = st.get("playersCount", 0)
                        result["hasAvatar"] = st.get("hasAvatar", False)
                        result["rejoins"] = st.get("rejoins", 0)
                    except json.JSONDecodeError:
                        pass
                    break
    else:
        result["state"] = "dead"
        log_path = Path(info["log"])
        if log_path.exists():
            lines = log_path.read_text().strip().splitlines()
            if lines:
                result["exitReason"] = lines[-1][:200]

    return result


def stop_client(cid):
    info = clients.get(cid)
    if not info:
        return False
    if info["proc"].poll() is None:
        info["proc"].terminate()
        try:
            info["proc"].wait(timeout=5)
        except subprocess.TimeoutExpired:
            info["proc"].kill()
    return True


class APIHandler(BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        pass  # silence access logs

    def respond(self, code, data):
        body = json.dumps(data, indent=2).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", len(body))
        self.end_headers()
        self.wfile.write(body)

    def read_body(self):
        length = int(self.headers.get("Content-Length", 0))
        if length == 0:
            return {}
        raw = self.rfile.read(length)
        try:
            return json.loads(raw)
        except json.JSONDecodeError as e:
            raise ValueError(f"bad JSON: {e} — got: {raw[:100]}")

    def safe_handle(self, handler):
        try:
            handler()
        except ValueError as e:
            self.respond(400, {"error": str(e)})
        except Exception as e:
            self.respond(500, {"error": str(e)})

    def do_GET(self):
        if self.path == "/health":
            alive = sum(1 for c in clients.values() if c["proc"].poll() is None)
            self.respond(200, {"ok": True, "clients": len(clients), "alive": alive})

        elif self.path == "/status":
            result = []
            with lock:
                for cid in sorted(clients.keys()):
                    st = get_client_status(cid)
                    if st:
                        result.append(st)
            total_rss = sum(c.get("rss_kb", 0) for c in result)
            total_pss = sum(c.get("pss_kb", 0) for c in result)
            alive = sum(1 for c in result if c["alive"])
            ingame = sum(1 for c in result if c.get("state") == "in-game")
            self.respond(200, {
                "clients": result,
                "summary": {
                    "total": len(result),
                    "alive": alive,
                    "in_game": ingame,
                    "total_rss_mb": total_rss // 1024,
                    "total_pss_mb": total_pss // 1024,
                }
            })

        elif self.path == "/cookies":
            cookies = [f.stem for f in sorted(COOKIE_DIR.glob("*.txt")) if f.stat().st_size > 0]
            self.respond(200, {"cookies": cookies, "count": len(cookies)})

        else:
            self.respond(404, {"error": "not found"})

    def do_POST(self):
        return self.safe_handle(self._do_post)

    def _do_post(self):
        if self.path == "/start":
            body = self.read_body()
            place_id = body.get("place_id")
            if not place_id:
                self.respond(400, {"error": "place_id required"})
                return

            seconds = body.get("seconds", 0)
            max_clients = body.get("max", 0)
            cookie_filter = body.get("accounts", [])

            cookie_files = sorted(COOKIE_DIR.glob("*.txt"))
            if cookie_filter:
                cookie_files = [f for f in cookie_files if f.stem in cookie_filter]
            if max_clients > 0:
                cookie_files = cookie_files[:max_clients]

            if not cookie_files:
                self.respond(400, {"error": "no cookie files found"})
                return

            launched = []
            for i, cf in enumerate(cookie_files):
                if cf.stat().st_size == 0:
                    continue
                cid = launch_client(cf, place_id, seconds)
                launched.append({"id": cid, "name": cf.stem})
                if i < len(cookie_files) - 1:
                    time.sleep(3)

            self.respond(200, {"launched": launched, "count": len(launched)})

        elif self.path == "/stop":
            body = self.read_body()
            client_id = body.get("id")

            if client_id:
                ok = stop_client(int(client_id))
                self.respond(200, {"stopped": ok, "id": client_id})
            else:
                stopped = []
                with lock:
                    for cid in list(clients.keys()):
                        if stop_client(cid):
                            stopped.append(cid)
                for f in Path("/tmp").glob("boblox-*.lock"):
                    f.unlink(missing_ok=True)
                self.respond(200, {"stopped": stopped, "count": len(stopped)})

        elif self.path == "/cookie":
            body = self.read_body()
            name = body.get("name")
            cookie = body.get("cookie")
            if not name or not cookie:
                self.respond(400, {"error": "name and cookie required"})
                return
            (COOKIE_DIR / f"{name}.txt").write_text(cookie.strip())
            self.respond(200, {"saved": name})

        else:
            self.respond(404, {"error": "not found"})

    def do_DELETE(self):
        if self.path.startswith("/cookie/"):
            name = self.path.split("/cookie/")[1]
            cf = COOKIE_DIR / f"{name}.txt"
            if cf.exists():
                cf.unlink()
                self.respond(200, {"deleted": name})
            else:
                self.respond(404, {"error": f"cookie {name} not found"})
        else:
            self.respond(404, {"error": "not found"})


def main():
    port = int(os.environ.get("RH_PORT", "8787"))
    server = HTTPServer(("0.0.0.0", port), APIHandler)
    print(f"RoHeadless API listening on :{port}")
    print(f"Endpoints:")
    print(f"  GET  /health          - server health")
    print(f"  GET  /status          - all client status + memory")
    print(f"  GET  /cookies         - list loaded cookies")
    print(f"  POST /start           - launch clients")
    print(f"  POST /stop            - stop all or one client")
    print(f"  POST /cookie          - add a cookie")
    print(f"  DEL  /cookie/<name>   - remove a cookie")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down...")
        with lock:
            for cid in list(clients.keys()):
                stop_client(cid)
        server.server_close()


if __name__ == "__main__":
    main()
