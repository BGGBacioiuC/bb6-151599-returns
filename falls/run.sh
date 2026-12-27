#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
cleanup_search() {
    rm -r "$tmp"
}
trap cleanup_search EXIT
python3 replay.py
c++ -std=c++17 -O3 search.cpp -o "$tmp/search"
for k in 5 6 7 8; do
    case "$k" in
        5|6) set -- 5000 500 .1 0 ;;
        7) set -- 15000 500 .01 0 ;;
        8) set -- 16000 500 .1 4 ;;
    esac
    python3 targets.py "$k" > "$tmp/targets"
    "$tmp/search" "$@" < "$tmp/targets" > "$tmp/result"
    tail -1 "$tmp/result"
    python3 replay.py "$k" < "$tmp/result"
done
