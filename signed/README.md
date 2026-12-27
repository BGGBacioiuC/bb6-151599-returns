# Even and odd counts for BB(6) machine 151599

**The decision remains open.** For `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC`, start with the binary word **1001110** (78). Apply the rule below, keeping the successive words in order, including the start.

> The machine halts from a blank tape in state A if and only if a finite prefix has more odd words than even words.

[Signed403.lean](Signed403.lean) proves both `Digits403.Signed.halt_iff` and `Digits403.Signed.nonhalt_iff`. One way to settle this machine is now to prove that every prefix has at least as many even words as odd words. A single strict odd majority would settle it in the other direction.

## First few words

The **balance** is the number of even words minus the number of odd words counted so far. The first two ties are legitimate. The balance starts at zero before counting 78.

| Index | Word | Parity | Balance including this word |
|---:|---|---|---:|
| 0 | `1001110` | even | 1 |
| 1 | `100111010000111` | odd | 0 |
| 2 | `1001110110011001110` | even | 1 |
| 3 | `10011101000110011001111001111` | odd | 0 |

## Rule

Use the [two binary word queries Read and Ask](https://github.com/BGGBacioiuC/bb6-151599-returns/tree/5b856cc3d89c7e74bdab2f0fd611ec593a0911e7/rank#two-rules-on-binary-words). An answer such as A(x) = y means Read(x) gives tag A and word y. A and C come from Read. B, G and E come from Ask. Also write T(x) = y1 when A(x1) = y. All letters here label calculations on words. Append digits at the right and retain all bits. Lean lists the rightmost bit first.

For an odd word r, use the following operation Low.

| Condition | Low(r) |
|---|---|
| C(r) = y | y11001111 |
| A(r) = y, A(y) = z | z1110 |

The next word for odd r is Low(r). For an even word x0 use this table.

| Condition | Next word |
|---|---|
| E(x) = y | y11 |
| B(x) = y, E(y) = z | z110 |
| B(x) = y, T(y) = z | z11 |
| G(x) = y, T(y) = z | z0 |
| G(x) = y, E(y) = z | Low(z11) |

The balance never enters the rule. `Step.unique` proves that two successful evaluations give the same next word. The theorem quantifies over finite prefixes, so it requires no assumption that all queries finish. The final word counts even if it has no successor.

## Why this detects an actual halt

Write H for the suffix `0011`, V(r) for r followed by `01001`, and m for the balance **before** the current word. Each bit b of a round input stands for the cell pair b1. Two extra leading pairs of ones are implicit. At step 9 from blank the round input is empty. The first two full rounds give `1001` and then `1001110011`. The latter is `100111` followed by H and is represented by 78 with m = 0.

* At an even word x0 the round input is x followed by m + 1 copies of H.
* At an odd word r with m positive the round input is V(r) followed by m − 1 copies of H.
* At an odd word with m zero, the previous update leads to a stop. The prefix now has one more odd word than even words.

A signed operation can cover several ordinary rounds. `Final` records a finite path to a stop in the represented round input, including the boundary case above. `exit_of_final` proves that an actual stop forces a finite path to an odd word at zero. `Exit.end` proves the converse. `Counts.exit` and `Exit.counts` then remove the running balance from the statement. In particular a tie by itself does not imply a halt.

## Reproduce

Run `python3 -B signed.py 12` to print twelve words, or `python3 -B signed.py --check` to run the test cases. The script compares all eight branches to ordinary rounds, then checks the full tape at 224 predicted checkpoints during three million raw transitions from blank. It also checks the [constructed K7 tape](https://github.com/BGGBacioiuC/bb6-151599-returns/tree/05075832e31a74b35b073bba05ac2513a7f269a2/falls). That separate start reaches a balance of −1 and the raw machine reaches C reading 1 after 249,109 defined transitions. The numerical tests are separate from the proof. A failed computation is inconclusive.

Run `sh verify.sh` with Lean 4.34.0, leanchecker, Python 3, curl, and shasum or sha256sum. The script uses the neighbouring rank directory in the repository or the bundled files in a standalone copy. The optional argument is a local checkout of [the upstream source](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/tree/65aa9e27e6fd9b14d4f0ff4adc15b7521c5d63b0). It checks source hashes, compiles in a fresh directory, rechecks all eleven modules with leanchecker and runs the numerical tests. The two main theorems use only `propext` and `Quot.sound`. See [the transcript](verification.txt).

This builds on the [pair and block analysis by fractal-geometry-explorer](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/4d73de3d2b3749b67ec00cc642408c20356b06d4/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/README.md), including [round analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/692) and [loss streaks](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/693). Google DeepMind's [Cryptids](https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_1RC0LD_1LBHHH_1RA1LD_1RA0RF_1RE0LC.lean) gives a segmented reduction for this table. Only the raw machine and TM semantics enter the Lean imports from upstream. This work was developed with AI assistance. No priority claim is made.
