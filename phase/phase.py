#!/usr/bin/env python3
"""Replay the two phases of BB(6) machine 151599 on binary strings."""

import argparse
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
if not (here / "signed.py").is_file():
    sys.path[:0] = [str(here.parent / "signed"), str(here.parent / "rank")]
from signed import H, raw_replay
from rank import ask, read

SEED = format(40345, "b")
SAMPLE = format(43965339323187153255, "b")


def must_a(w):
    code, z = read(w)
    if code != "A":
        raise ValueError("A answer required")
    return z


def convert(w, n, labels, rounds):
    tag, t = read(w)
    if tag == "C":
        return "P", t, n, labels[0], rounds
    return "B", must_a(t) + "1", n, labels[1], rounds + 1


def row(phase, x, m):
    """Output phase, word, block count, label and elapsed T rounds."""
    if phase == "P":
        if m == 0:
            raise ValueError("terminal")
        return convert(x + "11001111", m - 1, "pq", 1)
    tag, w = ask(x)
    if tag == "G":
        sub, y = read(w)
        if sub == "C":
            return "B", y + "11", m + 1, "g", 1
        return convert(y + "00111", m, "!h", 1)
    if tag == "E":
        return convert(w, m + 1, "uv", 1)
    sub, y = read(w)
    if sub == "C":
        return convert(y + "11", m + 1, "st", 1)
    if not y.endswith("00"):
        raise ValueError("B answer on an odd word must lead to a Z suffix")
    tag, z = read(y[:-2] + "1")
    if tag == "C":
        return "B", z, m + 2, "a", 2
    return convert(z + "111", m + 1, "bc", 2)


def trace(x, m, start, limit):
    phase, label = "B", "-"
    while start <= limit:
        yield start, phase, x, m, label
        if start == limit or (phase == "P" and m == 0):
            return
        phase, x, m, label, cost = row(phase, x, m)
        start += cost


def tapes(rows, limit, blank=True):
    """A pending state with a spare block predicts the next round input."""
    out = {}
    seen = set()
    for r, phase, x, m, label in rows:
        seen.add(label)
        assert label != "!" and m >= 0
        if phase == "B":
            assert not blank or not x.endswith("101100111")
            tape = x + "11" + H * (m + 1)
        elif m:
            tape = x + "11001111" + "01001" + H * (m - 1)
            r += 1
        else:
            continue
        if r <= limit:
            assert out.setdefault(r, tape) == tape
    return out, seen


def check_rows():
    """For each completed row compare both predicted physical words."""
    labels = set()
    for value in range(1, 8192, 2):
        x = format(value, "b")
        for phase in ("B", "P"):
            new, y, m, label, cost = row(phase, x, 3)
            labels.add(label)
            out, _ = tapes([(0, phase, x, 3, "-"), (cost, new, y, m, label)], 5, False)
            w = out[min(out)]
            for _ in range(max(out) - min(out)):
                w = must_a(w + "1") + "1"
            assert w == out[max(out)]
    assert labels == set("pqghuvstabc"), labels
    print("All 11 row labels covered. Both phases agree with full rounds on 8,192 inputs.")


def check():
    if not __debug__:
        raise RuntimeError("run without Python optimization flags")
    check_rows()
    rows = list(trace(SEED, 0, 4, 398))
    expect, seen = tapes(rows, 398)
    raw = raw_replay(set(), 0, "A", 3, 3_000_000, expect)
    assert raw == (3_000_000, False, 398, len(expect)), raw
    print(f"Blank tape through 3,000,000 transitions. All {len(expect)} predicted tapes agree.")
    print("Rows observed from blank", "".join(sorted(seen - {"-"})))
    sample = list(trace(SAMPLE, 1, 0, 5))
    assert [(s, int(x, 2), m, label) for _, s, x, m, label in sample] == [
        ("B", 43965339323187153255, 1, "-"),
        ("P", 5495667415550414793, 2, "s"),
        ("P", 7010901310687854765260551690912314997019024585, 1, "p"),
        ("P", 448697683884022704976675308220889352928345093705, 0, "p"),
    ]
    assert SAMPLE.endswith("101100111")
    cells = "".join(b + "1" for b in "11" + SAMPLE + "11" + H * 2)
    tape = {i - len(cells) for i, b in enumerate(cells) if b == "1"}
    expect, _ = tapes(sample, 3, blank=False)
    raw = raw_replay(tape, 0, "E", 0, 60_000, expect)
    assert raw == (52_945, True, 3, 3), raw
    print("Constructed tape only. The s,p,p path reaches C1 after 52,945 transitions.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--sample", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
        return
    print("round  row  phase  blocks  balance  parameter")
    for n, s, x, m, label in trace(*((SAMPLE, 1, 0) if args.sample else (SEED, 0, 4)), 40):
        print(f"{n:5}  {label:3}  {s:5}  {m:6}  {m - int(s == 'P'):7}  {int(x, 2)}")


if __name__ == "__main__":
    main()
