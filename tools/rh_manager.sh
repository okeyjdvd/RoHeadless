#!/bin/bash
set -euo pipefail

# RoHeadless Multi-Client Manager
# Usage: rh_manager.sh <command> [options]
#   start   --place <id> [--cookies <dir>] [--seconds <n>] [--max <n>]
#   status
#   stop    [--client <n>]
#   measure

BIN=/root/RoHeadless/build/client/roblox
COOKIE_DIR=/root/cookies
STATE_DIR=/tmp/rh_manager
LOG_DIR=/tmp/rh_logs
PID_DIR="$STATE_DIR/pids"

mkdir -p "$COOKIE_DIR" "$STATE_DIR" "$LOG_DIR" "$PID_DIR"

cmd_start() {
    local place_id=""
    local cookie_dir="$COOKIE_DIR"
    local seconds=0
    local max_clients=0

    while [[ $# -gt 0 ]]; do
        case "$1" in
            --place)    place_id="$2"; shift 2;;
            --cookies)  cookie_dir="$2"; shift 2;;
            --seconds)  seconds="$2"; shift 2;;
            --max)      max_clients="$2"; shift 2;;
            *)          echo "Unknown option: $1"; exit 1;;
        esac
    done

    if [[ -z "$place_id" ]]; then
        echo "Error: --place <id> required"
        exit 1
    fi

    local cookie_files=("$cookie_dir"/*)
    local count=${#cookie_files[@]}

    if [[ $count -eq 0 ]]; then
        echo "No cookie files in $cookie_dir"
        echo "Add one file per account: each file contains just the .ROBLOSECURITY value"
        echo "  e.g. echo 'COOKIE_VALUE' > $cookie_dir/account1.txt"
        exit 1
    fi

    if [[ $max_clients -gt 0 && $max_clients -lt $count ]]; then
        count=$max_clients
    fi

    # Clean stale locks
    rm -f /tmp/boblox-*.lock

    echo "=== RoHeadless Manager ==="
    echo "Place:   $place_id"
    echo "Clients: $count"
    echo "Seconds: $([ $seconds -eq 0 ] && echo 'unlimited' || echo $seconds)"
    echo ""

    local launched=0
    for i in $(seq 0 $((count - 1))); do
        local cookie_file="${cookie_files[$i]}"
        local name=$(basename "$cookie_file" .txt)
        local cookie=$(cat "$cookie_file" | tr -d '[:space:]')
        local client_id=$((i + 1))
        local log="$LOG_DIR/${client_id}_${name}.log"

        # Remove lock so same-machine clients don't block each other
        rm -f /tmp/boblox-*.lock

        $BIN --headless \
            --place-id "$place_id" \
            --roblosecurity "$cookie" \
            --seconds "$seconds" \
            --anti-afk \
            --status-json \
            --no-gui \
            --no-scripts \
            --no-physics \
            > "$log" 2>&1 &

        local pid=$!
        echo "$pid" > "$PID_DIR/$client_id"
        echo "$name" > "$STATE_DIR/name_$client_id"
        echo "$place_id" > "$STATE_DIR/place"
        echo "$count" > "$STATE_DIR/count"

        launched=$((launched + 1))
        echo "[$client_id] Launched $name  PID=$pid"

        # Stagger launches to avoid auth rate limits
        if [[ $i -lt $((count - 1)) ]]; then
            sleep 3
        fi
    done

    echo ""
    echo "$launched clients launched. Use 'rh_manager.sh status' to check."
}

cmd_status() {
    if [[ ! -f "$STATE_DIR/count" ]]; then
        echo "No active session. Use 'rh_manager.sh start' first."
        exit 0
    fi

    local count=$(cat "$STATE_DIR/count")
    local place=$(cat "$STATE_DIR/place" 2>/dev/null || echo "?")
    local alive=0
    local ingame=0

    echo "=== RoHeadless Status ==="
    echo "Place: $place"
    echo ""
    printf "%-4s %-20s %-6s %-8s %-10s %-8s %-10s %-8s\n" \
        "#" "Account" "PID" "Alive" "State" "World" "Instances" "RSS MB"
    echo "---- -------------------- ------ -------- ---------- -------- ---------- --------"

    for i in $(seq 1 $count); do
        local pid=$(cat "$PID_DIR/$i" 2>/dev/null || echo "0")
        local name=$(cat "$STATE_DIR/name_$i" 2>/dev/null || echo "?")
        local log="$LOG_DIR/${i}_${name}.log"

        if [[ -d "/proc/$pid" ]]; then
            local rss_kb=$(awk '/VmRSS/{print $2}' /proc/$pid/status 2>/dev/null || echo 0)
            local rss_mb=$((rss_kb / 1024))
            local state=$(grep -oP '"state":"[^"]*"' "$log" 2>/dev/null | tail -1 | grep -oP ':"[^"]*"' | tr -d ':"')
            local world=$(grep -oP '"worldReady":(true|false)' "$log" 2>/dev/null | tail -1 | grep -oP '(true|false)')
            local instances=$(grep -oP '"instances":[0-9]+' "$log" 2>/dev/null | tail -1 | grep -oP '[0-9]+$')

            printf "%-4s %-20s %-6s %-8s %-10s %-8s %-10s %-8s\n" \
                "$i" "$name" "$pid" "YES" "${state:-?}" "${world:-?}" "${instances:-?}" "$rss_mb"
            alive=$((alive + 1))
            [[ "$state" == "in-game" ]] && ingame=$((ingame + 1))
        else
            local reason=$(tail -1 "$log" 2>/dev/null | head -c 60)
            printf "%-4s %-20s %-6s %-8s %s\n" \
                "$i" "$name" "$pid" "DEAD" "$reason"
        fi
    done

    echo ""
    echo "Alive: $alive/$count  In-game: $ingame/$count"

    if [[ $alive -gt 0 ]]; then
        echo ""
        echo "=== System Memory ==="
        free -m
    fi
}

cmd_stop() {
    local target=""
    while [[ $# -gt 0 ]]; do
        case "$1" in
            --client) target="$2"; shift 2;;
            *)        echo "Unknown option: $1"; exit 1;;
        esac
    done

    if [[ ! -f "$STATE_DIR/count" ]]; then
        echo "No active session."
        exit 0
    fi

    local count=$(cat "$STATE_DIR/count")

    if [[ -n "$target" ]]; then
        local pid=$(cat "$PID_DIR/$target" 2>/dev/null || echo "0")
        if [[ "$pid" != "0" ]] && kill -0 "$pid" 2>/dev/null; then
            kill "$pid" 2>/dev/null
            echo "Stopped client $target (PID $pid)"
        else
            echo "Client $target not running"
        fi
    else
        for i in $(seq 1 $count); do
            local pid=$(cat "$PID_DIR/$i" 2>/dev/null || echo "0")
            if [[ "$pid" != "0" ]] && kill -0 "$pid" 2>/dev/null; then
                kill "$pid" 2>/dev/null
                echo "Stopped client $i (PID $pid)"
            fi
        done
        rm -rf "$STATE_DIR"/*
        rm -f /tmp/boblox-*.lock
        echo "All clients stopped."
    fi
}

cmd_measure() {
    if [[ ! -f "$STATE_DIR/count" ]]; then
        echo "No active session."
        exit 0
    fi

    local count=$(cat "$STATE_DIR/count")
    local total_rss=0
    local total_pss=0
    local alive=0

    echo "=== Memory Measurement ==="
    for i in $(seq 1 $count); do
        local pid=$(cat "$PID_DIR/$i" 2>/dev/null || echo "0")
        local name=$(cat "$STATE_DIR/name_$i" 2>/dev/null || echo "?")

        if [[ -d "/proc/$pid" ]]; then
            local rss=$(awk '/VmRSS/{print $2}' /proc/$pid/status 2>/dev/null || echo 0)
            local pss=$(awk '/^Pss:/{print $2}' /proc/$pid/smaps_rollup 2>/dev/null || echo 0)
            echo "[$i] $name  RSS=$((rss/1024))MB  PSS=$((pss/1024))MB"
            total_rss=$((total_rss + rss))
            total_pss=$((total_pss + pss))
            alive=$((alive + 1))
        fi
    done

    if [[ $alive -gt 0 ]]; then
        echo ""
        echo "Total RSS: $((total_rss/1024))MB  Total PSS: $((total_pss/1024))MB"
        echo "Avg RSS:   $((total_rss/alive/1024))MB  Avg PSS: $((total_pss/alive/1024))MB"
        echo "Alive: $alive"
    fi

    echo ""
    free -m
}

case "${1:-help}" in
    start)   shift; cmd_start "$@";;
    status)  cmd_status;;
    stop)    shift; cmd_stop "$@";;
    measure) cmd_measure;;
    *)
        echo "RoHeadless Multi-Client Manager"
        echo ""
        echo "Usage: $0 <command> [options]"
        echo ""
        echo "Commands:"
        echo "  start   --place <id> [--seconds <n>] [--max <n>]"
        echo "  status  Show all client status"
        echo "  stop    [--client <n>]  Stop all or one client"
        echo "  measure Detailed memory per client"
        echo ""
        echo "Cookie setup:"
        echo "  mkdir -p /root/cookies"
        echo "  echo 'COOKIE_VALUE' > /root/cookies/account1.txt"
        echo "  echo 'COOKIE_VALUE' > /root/cookies/account2.txt"
        echo ""
        ;;
esac
