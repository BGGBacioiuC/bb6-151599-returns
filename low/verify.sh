#!/bin/sh
# Default of 2.4 million rows runs the two implementations side by side.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mode=short
n=2400000
case "${1:-}" in
  --long) mode=long; n=80000000 ;;
  "") ;;
  *) echo "Use sh verify.sh [--long]" >&2; exit 64 ;;
esac
"${CXX:-c++}" -std=c++17 -Wall -Wextra -O3 check.cpp -o "$work/check"
"$work/check" "$n" > "$work/result"
cat "$work/result"
diff -u "$mode.txt" "$work/result"
echo "Replay matches $mode.txt."
python3 -B lows.py
"${CXX:-c++}" -std=c++17 -Wall -Wextra -O3 lows.cpp -o "$work/lows"
"$work/lows" "$n" > "$work/log"
awk -v n="$n" '$1 < n' lows.txt > "$work/expected"
diff -u "$work/expected" "$work/log"
echo "The low-point trace matches the first $n rows."
