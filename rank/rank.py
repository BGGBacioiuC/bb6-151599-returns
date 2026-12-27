#!/usr/bin/env python3
"""Explore the finite-rank criterion for machine 151599 using tape-order words."""

import argparse
from functools import lru_cache

TABLE = "1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC"


@lru_cache(maxsize=2048)
def read(w):
    """The Read query of Digits403.Eval returns A or C."""
    if not w or w[-1] == "0":
        return "A", w[:-1] + "1"
    result, y = ask(w[:-1])
    if result == "B":
        return "A", y + "00"
    if result == "G":
        return "A", y + "001"
    return "C", y


@lru_cache(maxsize=2048)
def ask(w):
    """The Ask query returns B, G or E."""
    if not w:
        return "B", "1"
    if w[-1] == "0":
        result, y = read(w[:-1])
        if result == "A":
            return "B", y
        return "E", y + "11"
    result, y = ask(w[:-1])
    if result == "E":
        return "G", y
    if result == "G":
        return "B", y + "01"
    result, z = read(y)
    if result == "C":
        return "G", z + "11"
    return "E", z + "1"


def direct(w, limit):
    """Count successful reads one by one up to a finite cutoff."""
    for k in range(limit + 1):
        signal, w = read(w)
        if signal == "C":
            return k
    raise RuntimeError("direct check reached cutoff")


def rank(w, budget=4096):
    """Replace rank(w) by a positive multiple of a shorter calculation plus an offset.

    A repeated argument implies no finite rank, since each tour adds
    a positive offset or has a strictly shrinking word. A resource
    limit is always reported as inconclusive.
    """
    factor, offset = 1, 0
    seen = set()
    for _ in range(budget):
        if w in seen:
            return None
        seen.add(w)
        if not w or w[-1] == "0":
            offset += factor
            w = w[:-1] + "1"
        elif w.endswith("01"):
            factor *= 2
            w = w[:-2]
        else:
            tag, y = ask(w[:-1])
            if tag == "E":
                return offset
            if tag == "G":
                offset += 3 * factor
                w = y + "1"
            else:
                offset += 2 * factor
                w = y
            factor *= 2
    raise RuntimeError("rank recursion reached cutoff")


def target(n):
    return 3 * ((1 << n) - 1)


def check_raw(limit=3_000_000):
    """Independent step-by-step replay from blank. Check the entire tape at every round."""
    table = TABLE.split("_")
    tape = set()
    pos, state = 0, "A"
    end = 3
    expected = ""
    rounds = -1
    for step in range(limit):
        if state == "E" and pos == end:
            pairs = "11" + expected
            cells = "".join(b + "1" for b in pairs)
            ones = {end - len(cells) + j for j, b in enumerate(cells) if b == "1"}
            assert tape == ones, (step, rounds)
            signal, w = read(expected + "1")
            assert signal == "A"
            expected = w + "1"
            end += 4
            rounds += 1
            last = step
        digit = int(pos in tape)
        write, move, state = table[ord(state) - ord("A")][3 * digit:3 * digit + 3]
        assert write in "01"
        if write == "1":
            tape.add(pos)
        else:
            tape.discard(pos)
        pos += 1 if move == "R" else -1
    assert (rounds, last) == (398, 2_999_431)
    print(f"Blank-tape cross-check passed at step 9 and all {rounds} further round ends through step {last}.")


def check():
    if not __debug__:
        raise RuntimeError("run without Python optimization flags")
    for n, expected in enumerate([None, 9, 65, 77, 93, 413, 765, 85245, 6141]):
        word = "0011" * n + "1"
        assert rank(word) == expected
        if n:
            assert direct(word, 100000) == expected
    for length in range(10):
        for i in range(1 << length):
            word = (format(i, f"0{length}b") if length else "")
            p = rank(word)
            if p is not None and p <= 1024:
                assert direct(word, 1024) == p
            else:
                for _ in range(1025):
                    a, word = read(word)
                    assert a == "A"
    print("Two rank implementations agree through n = 8 and for bounded reads of all words of length at most 9.")
    # Seven blocks on the constructed tape in Witness403.K7. The first
    # two protective pairs are implicit. Seven more blocks encode index 7.
    region = (
        "00000010000000001010000000100011000011000001011100000001000011"
        "10010101000001000100000000111100110011110011010101010110010110"
        "11010001011101111011001000110000110001101000001010101001010000"
        "00000001011011100101010100000111001111010001010111010111011001"
    )
    word = "1" + region + "0011" * 14 + "1"
    assert rank(word) == direct(word, 381) == target(7) == 381
    print("Constructed tape with seven blocks gives the exact hit 381 at n = 7.")
    check_raw()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=12, help="last index to display")
    parser.add_argument("--check", action="store_true", help="compare two algorithms and a raw replay")
    args = parser.parse_args()
    if args.check:
        check()
        return
    if not 0 <= args.n <= 200:
        parser.error("choose an index from 0 to 200 for this small demonstrator")
    print("  n      target      finite rank")
    for n in range(args.n + 1):
        p = rank("0011" * n + "1")
        print(f"{n:3} {target(n):11} {p if p is not None else 'no finite rank (repeated argument)'}")


if __name__ == "__main__":
    main()
