#!/usr/bin/env python3
"""Check all recorded low points against the literal patterns in Lean."""
from collections import Counter
from pathlib import Path
import re
root = Path(__file__).resolve().parent
def word(file, name):
    text = (root / file).read_text()
    return re.search(r'def ' + name + r' := bits "([01]+)"', text)[1]

a = word("Filter403.lean", "start")
b = word("Recovery403.lean", "second")
counts = Counter()
previous = -1
for row in (root / "lows.txt").read_text().splitlines():
    number, tail, history, rebound, _ = row.split()
    if not previous < int(number) < 80000000 or len(tail) != 62:
        raise ValueError(row)
    previous = int(number)
    if not history.endswith("pp") or set(tail) - set("01"):
        raise ValueError(row)
    if tail.endswith(a) and rebound.startswith("qhgc"):
        counts["primary"] += 1
    elif tail.endswith(b) and rebound.startswith("qhhgc"):
        counts["secondary"] += 1
    else:
        raise ValueError(row)
if counts != {"primary": 405, "secondary": 10}:
    raise ValueError(counts)
print("20-bit ending", a, counts["primary"])
print("54-bit ending", b, counts["secondary"])
print("All 415 recorded lows satisfy the hypothesis on this sample.")
