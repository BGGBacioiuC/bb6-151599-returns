"""Generate candidate left-call words for a run of losses on machine 151599.

Usage: python3 targets.py 8 > case8
The binary alphabet here is an alphabet of pairs. Pair 0 is 01, pair 1 is 11.
Call letters are D→E, D→B, B→E, B→B respectively numbered 0,1,2,3.
The call transducer and left-language filter follow fractal-geometry-explorer's
region/falls.py. The search uses whole finite languages of calls.
"""
from collections import defaultdict
import sys

# T[c,l] contains (left calls, final bit) for one pair initially c
# receiving a visit whose request and response together are l.
T = {
    (0, 0): [("", 1)],
    (0, 3): [("", 1)],
    (1, 0): [("02", 0), ("0310", 1), ("10", 1)],
    (1, 1): [("030", 1)],
    (1, 2): [("0", 0), ("110", 1)],
    (1, 3): [("10", 1)],
}
EMPTY = (-1, -1, -1, -1)


def guide_minimize(rows):
    """Quotient an all-accepting partial DFA, then number from its root."""
    classes = [0] * len(rows)
    while True:
        index = {}
        finer = []
        for i, row in enumerate(rows):
            key = classes[i], tuple(-1 if j < 0 else classes[j] for j in row)
            finer.append(index.setdefault(key, len(index)))
        if finer == classes:
            break
        classes = finer
    representatives = {v: i for i, v in enumerate(classes)}
    order = [classes[0]]
    lookup = {order[0]: 0}
    out = []
    for v in order:
        row = []
        for j in rows[representatives[v]]:
            if j < 0:
                row.append(-1)
                continue
            c = classes[j]
            if c not in lookup:
                lookup[c] = len(order)
                order.append(c)
            row.append(lookup[c])
        out.append(tuple(row))
    return out


def initial_guide():
    """Close the last four visits under prepending an arbitrary pair."""
    edges = set()
    while True:
        n = len(edges)
        work = [("", c, "") for c in (0, 1)]
        seen = set(work)
        for left, c, right in work:
            for l in range(4):
                for emitted, d in T.get((c, l), ()):
                    h = left
                    for a in emitted:
                        if (h, int(a)) not in edges:
                            break
                        h = (h + a)[-4:]
                    else:
                        edges.add((right, l))
                        item = h, d, (right + str(l))[-4:]
                        if item not in seen:
                            seen.add(item)
                            work.append(item)
        if len(edges) == n:
            break
    order = [""]
    lookup = {"": 0}
    rows = []
    for h in order:
        row = []
        for l in range(4):
            if (h, l) not in edges:
                row.append(-1)
                continue
            v = (h + str(l))[-4:]
            if v not in lookup:
                lookup[v] = len(order)
                order.append(v)
            row.append(lookup[v])
        rows.append(tuple(row))
    return guide_minimize(rows)


def refine(rows):
    """Keep the possible states of one more pair and the old guide."""
    start = frozenset({(0, 0), (0, 1)})
    order = [start]
    index = {start: 0}
    out = []
    for states in order:
        row = []
        for l in range(4):
            successors = set()
            for q, c in states:
                for emitted, d in T.get((c, l), ()):
                    r = q
                    for a in emitted:
                        r = rows[r][int(a)]
                        if r < 0:
                            break
                    else:
                        successors.add((r, d))
            key = frozenset(successors)
            if not key:
                row.append(-1)
                continue
            if key not in index:
                index[key] = len(order)
                order.append(key)
            row.append(index[key])
        out.append(tuple(row))
    return guide_minimize(out)


class Words:
    """A partial acyclic DFA for a finite set of words."""
    def __init__(self, arcs, accepting, root=0):
        self.arcs = arcs
        self.accepting = accepting
        self.root = root

    def compact(self):
        """Hash equivalent suffix languages in reverse topological order."""
        parents = defaultdict(list)
        counts = [0] * len(self.arcs)
        work = []
        for i, row in enumerate(self.arcs):
            for j in row:
                if j >= 0:
                    counts[i] += 1
                    parents[j].append(i)
            if not counts[i]:
                work.append(i)
        new = [-1] * len(self.arcs)
        table, accepting, index = [], set(), {}
        for i in work:
            for p in parents[i]:
                counts[p] -= 1
                if counts[p] == 0:
                    work.append(p)
            row = tuple(new[j] if j >= 0 else -1 for j in self.arcs[i])
            final = i in self.accepting
            if row == EMPTY and not final:
                continue
            key = row, final
            if key not in index:
                index[key] = len(table)
                if final:
                    accepting.add(len(table))
                table.append(row)
            new[i] = index[key]
        assert len(work) == len(self.arcs)
        if new[self.root] < 0:
            raise RuntimeError("no candidates remain")
        return Words(table, accepting, new[self.root])

    def image(self, bit, prefix, guide):
        """Push the whole language through a column, intersecting the guide."""
        def closure(states):
            work = list(states)
            for s, i, c in work:
                if s:
                    continue
                for l, j in enumerate(self.arcs[i]):
                    if j < 0:
                        continue
                    for u, d in T.get((c, l), ()):
                        t = u, j, d
                        if t not in states:
                            work.append(t)
                            states.add(t)
            return frozenset((s, i, c) for s, i, c in states
                             if s or i in self.accepting)

        root = 0, closure({(prefix, self.root, bit)})
        work, index = [root], {root: 0}
        rows, accepting = [], set()
        for i, (q, states) in enumerate(work):
            if any(not s for s, _, _ in states):
                accepting.add(i)
            row = []
            for l, q2 in enumerate(guide[q]):
                if q2 < 0:
                    row.append(-1)
                    continue
                nxt = closure({(s[1:], j, c) for s, j, c in states
                               if s and s[0] == str(l)})
                if not nxt:
                    row.append(-1)
                    continue
                key = q2, nxt
                if key not in index:
                    index[key] = len(work)
                    work.append(key)
                row.append(index[key])
            rows.append(tuple(row))
        return Words(rows, accepting).compact()

    def count(self):
        counts = []
        for i, row in enumerate(self.arcs):
            counts.append(int(i in self.accepting) + sum(counts[j] for j in row if j >= 0))
        return counts[self.root]

    def words(self, i=None):
        if i is None:
            i = self.root
        if i in self.accepting:
            yield ""
        for a, j in enumerate(self.arcs[i]):
            if j >= 0:
                for s in self.words(j):
                    yield str(a) + s


def targets(k, guide):
    # Begin at the rightmost cut with the empty history. The first four
    # columns are constrained to finish with 1001, i.e. no trailing 0011.
    d = Words([EMPTY], {0})
    for i, final in enumerate((1, 0, 0, 1)):
        # At these four positions the candidate list is tiny.
        options = set()
        for x in d.words():
            stack = [("0" if i % 2 == 0 else "", 1)]
            for a in x:
                stack = [(u + p, h) for u, c in stack
                         for p, h in T.get((c, int(a)), ())]
            for u, c in stack:
                if c != final:
                    continue
                q = 0
                for a in u:
                    q = guide[q][int(a)]
                    if q < 0:
                        break
                else:
                    options.add(u)
        rows, end = [list(EMPTY)], set()
        for w in sorted(options):
            q = 0
            for a in map(int, w):
                if rows[q][a] < 0:
                    rows[q][a] = len(rows)
                    rows.append(list(EMPTY))
                q = rows[q][a]
            end.add(q)
        d = Words(rows, end).compact()
    assert set(d.words()) == {"03100203002", "100203002"}
    # Every additional round introduces two new pairs. Then cross the
    # k initial copies of 0011 from right to left.
    for i in range(4, 2 * k):
        d = d.image(1, "0" if i % 2 == 0 else "", guide)
    for c in "1100" * k:
        d = d.image(int(c), "", guide)
    return d


def main():
    k = int(sys.argv[1])
    if k < 2:
        raise ValueError("use at least two blocks")
    guide = initial_guide()
    for _ in range(6):
        guide = refine(guide)
    d = targets(k, guide)
    n = d.count()
    print(f"{k} blocks, {len(guide)} guide states, {len(d.arcs)} DAG nodes, {n} words",
          file=sys.stderr)
    print(len(guide))
    for row in guide:
        print(*row)
    if n < 3000:
        print(n)
        for w in d.words():
            print(w)
    else:
        print(-len(d.arcs), d.root)
        for i, row in enumerate(d.arcs):
            print(*row, int(i in d.accepting))


if __name__ == "__main__":
    main()
