"""Print a finite prefix of the return program for BB(6) machine 151599.

The Lean definition in Returns.lean is authoritative. Both strings have their
next letter on the left. The empty input represents 01 followed by zeros.
"""
import argparse


RULES = {
    "J": {"C": "E", "E": "CB", "D": "CCU", "": "CCC"},
    "B": {"C": "D", "E": "JJB", "D": "CBU", "": "CD"},
    "U": {"C": "JJJ", "E": "CCU", "D": "CCJJJ", "": None},
}
SEED = ("B", "", "")


def step(op, todo, word):
    rhs = RULES[op][word[:1]]
    if rhs is None:
        return None
    word = word[1:]
    if rhs[-1] in RULES:
        return rhs[-1], rhs[:-1][::-1] + todo, word
    word = rhs + word
    count = len(todo) - len(todo.lstrip("C"))
    word = "C" * count + word
    todo = todo[count:]
    return todo[:1] or "B", todo[1:], word


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", nargs="?", type=int, default=12)
    limit = parser.parse_args().limit
    if limit < 0:
        parser.error("limit must be nonnegative")
    job = SEED
    print("   n  op  pending                 input")
    for n in range(limit + 1):
        op, pending, word = job
        print(f"{n:4}   {op}  {pending or '-':22}  {word or '-'}")
        if n == limit:
            break
        job = step(*job)
        if job is None:
            print("The program fails on U with empty input.")
            return
    print(f"Displayed {limit} program steps. A finite trace leaves the question open.")


if __name__ == "__main__":
    main()
