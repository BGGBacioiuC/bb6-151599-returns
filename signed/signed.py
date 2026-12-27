#!/usr/bin/env python3
"""Explore the signed criterion for table 151599 using ordinary binary strings."""

import argparse
from pathlib import Path
import sys

# In the public tree use the neighbouring rank directory. The stand-alone
# archive and verification script keep the same files together.
if not Path(__file__).with_name("rank.py").is_file():
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rank"))
from rank import TABLE, ask, read

START = "1001110"
H = "0011"


def low(x):
    """Odd case. Return the new word and the branch taken."""
    tag, y = read(x)
    if tag == "C":
        return y + "11001111", "C"
    tag, z = read(y)
    assert tag == "A"
    return z + "1110", "AA"


def step(x):
    """The word alone determines its successor. No counter is an input."""
    if x[-1] == "1":
        return low(x)
    tag, y = ask(x[:-1])
    if tag == "E":
        return y + "11", "E"
    answer, z = read(y + "1")
    if tag == "B":
        if answer == "C":
            return z + "110", "BE"
        return z + "111", "BT"
    if answer == "A":
        return z + "10", "GT"
    w, branch = low(z + "11")
    return w, "GE" + branch


def iterate(steps, x=START, balance=0):
    """Include the final odd word, if any, even if it has no successor."""
    for index in range(steps):
        balance += 1 if x[-1] == "0" else -1
        yield index, x, balance
        if balance < 0:
            return
        if index + 1 < steps:
            x, _ = step(x)


def folded(x, k):
    """Round input represented by a word and its balance before the update."""
    if x[-1] == "0":
        return x[:-1] + H * (k + 1)
    if k > 0:
        return x + "01001" + H * (k - 1)
    return None  # The preceding round input is already a stop.


def check_transition(x, k):
    """Compare one signed operation to literal calls of the full round."""
    w = folded(x, k)
    assert w is not None
    y, branch = step(x)
    k += 1 if x[-1] == "0" else -1
    rounds = {"C": 1, "AA": 1, "E": 1, "BE": 2, "BT": 2,
              "GT": 2, "GEC": 3, "GEAA": 3}[branch]
    after = folded(y, k)
    for i in range(rounds):
        tag, z = read(w + "1")
        if tag == "C":
            assert i + 1 == rounds and after is None
            assert k == 0 and y[-1] == "1"
            return y, k, branch, 0
        w = z + "1"
    assert w == after
    return y, k, branch, rounds


def checkpoints(x, k, limit, offset):
    """Indexed by the number of completed rounds, including the initial one."""
    out = {}
    while offset <= limit:
        w = folded(x, k)
        if w is None:
            break
        out[offset] = w
        x, k, _, n = check_transition(x, k)
        offset += n
    return out


def raw_replay(tape, pos, state, end, stop, expected):
    """Run the original table, checking every cell at signed checkpoints."""
    transitions = TABLE.split("_")
    matches = 0
    count = -1
    for j in range(stop + 1):
        if state == "E" and pos == end:
            count += 1
            if count in expected:
                cells = "".join(b + "1" for b in "11" + expected[count])
                ones = {end - len(cells) + i for i, b in enumerate(cells) if b == "1"}
                assert tape == ones, (count, j)
                matches += 1
            end += 4
        d = 3 * int(pos in tape)
        wr, move, new = transitions[ord(state) - ord("A")][d:d+3]
        if wr == "-":
            assert (state, d) == ("C", 3)
            return j, True, count, matches
        if j == stop:
            return j, False, count, matches
        if wr == "1":
            tape.add(pos)
        else:
            tape.discard(pos)
        pos += 1 if move == "R" else -1
        state = new


def check():
    if not __debug__:
        raise RuntimeError("run without Python optimization flags")
    assert int(START, 2) == 78
    assert [int(w, 2) for _, w, _ in iterate(3)] == [78, 20103, 322766]
    branches = set()
    tested = 0
    for n in range(1, 12):
        for i in range(1 << n):
            x = format(i, f"0{n}b")
            for k in (int(x[-1]), 3):
                _, _, branch, _ = check_transition(x, k)
                branches.add(branch)
                tested += 1
    assert branches == {"C", "AA", "E", "BE", "BT", "GT", "GEC", "GEAA"}
    print(f"All eight branches agree with the full round on {tested} test cases.")

    checks = checkpoints(START, 0, 398, 2)
    result = raw_replay(set(), 0, "A", 3, 3_000_000, checks)
    assert result == (3_000_000, False, 398, len(checks)), result
    print(f"Blank tape through 3,000,000 steps. All {len(checks)} predicted tapes agree.")

    # The constructed K7 tape in falls/Witness403.lean. Three initial
    # pairs of ones include the two implicit pairs. Seven H blocks follow.
    region = (
        "00000010000000001010000000100011000011000001011100000001000011"
        "10010101000001000100000000111100110011110011010101010110010110"
        "11010001011101111011001000110000110001101000001010101001010000"
        "00000001011011100101010100000111001111010001010111010111011001"
    )
    x = "1" + region + "0"
    amounts = [k for _, _, k in iterate(20, x, 6)]
    assert amounts == [7, 6, 5, 4, 3, 2, 1, 0, -1], amounts
    checks = checkpoints(x, 6, 8, 0)
    cells = "".join(b + "1" for b in "111" + region + H * 7)
    tape = {i - len(cells) for i, b in enumerate(cells) if b == "1"}
    result = raw_replay(tape, 0, "E", 0, 250_000, checks)
    assert result == (249_109, True, 7, 8), result
    print("Constructed K7 tape. Signed balance reaches -1. Raw machine reaches C1 after 249,109 transitions.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("count", nargs="?", type=int, default=15)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
        return
    if not 1 <= args.count <= 500:
        parser.error("choose a count from 1 to 500 for this small demonstrator")
    print("index  parity  balance  word in binary")
    for j, x, k in iterate(args.count):
        print(f"{j:5}  {'odd' if x[-1] == '1' else 'even':6}  {k:7}  {x}")


if __name__ == "__main__":
    main()
