"""Replay a constructed two-symbol tape directly on machine 151599."""

from pathlib import Path
import sys

TABLE = "1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC".split("_")


def run(region, k, cycles, cap=100000000):
    pairs = region + "0011" * k
    cells = [int(bit) for p in pairs for bit in (p, "1")]
    suffix = [int(i) for i in "01011111"]
    p = edge = len(cells)
    state = "E"
    low = edge
    cells.extend([0] * (4 * cycles + 32))
    trace = []
    for n in range(cap):
        if state == "E" and p == edge:
            assert not any(cells[p:])
            assert all(cells[1:p:2])
            m = 0
            while 8 * (m + 1) <= p and cells[p - 8*m - 8:p - 8*m] == suffix:
                m += 1
            trace.append((m, n))
            if len(trace) == cycles + 1:
                return trace, None, low
            edge += 4
        s = TABLE[ord(state) - 65]
        a = cells[p] * 3
        w, d, q = s[a:a+3]
        if w == "-":
            assert state == "C" and cells[p] == 1
            return trace, n, low
        cells[p] = int(w)
        p += 1 if d == "R" else -1
        state = q
        low = min(low, p)
        assert 0 <= p < len(cells)
    raise RuntimeError("step bound")


def check(w, k):
    assert set(w) <= {"0", "1"}
    print(f"{k} losses from a region of 3 + {len(w)} pairs")
    a, h, m = run("111" + w, 20, k)
    print("Twenty-block replay", a)
    assert h is None and m >= 6
    assert [i for i, n in a] == list(range(20, 19-k, -1))
    a, h, m = run("111" + w, k-1, k)
    print("Short replay", a, "C1 at", h)
    assert h and m >= 6
    assert [i for i, n in a] == list(range(k-1, -1, -1))
    return h


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks are active.")
    if len(sys.argv) > 1:
        k = int(sys.argv[1])
        fields = sys.stdin.read().splitlines()[-1].split()
        assert fields[0] == "found" and int(fields[1]) == len(fields[2])
        check(fields[2], k)
    else:
        for line in Path(__file__).with_name("regions.txt").read_text().splitlines():
            k, w, halt = line.split()
            assert check(w, int(k)) == int(halt)
