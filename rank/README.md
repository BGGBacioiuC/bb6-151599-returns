# A finite rank criterion for BB(6) machine 151599

**The decision remains open.** For the table `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC`, Lean proves that the following two statements are equivalent.

1. The machine halts from a blank tape in state A.
2. For some integer n ≥ 0, the word `(0011)^n 1` has rank exactly **3 × (2ⁿ − 1)**.

A word has finite rank m if the read rule below returns A exactly m times and then C. After each A, use its output as the next input. A computation that never reaches C has no finite rank. The counts in this test count successful reads. They have different units from raw machine steps and completed rounds.

[Rank403.lean](Rank403.lean) proves both `Digits403.halt_iff_rank` and the following alternative, `Digits403.nonhalt_iff_bound`.

> The machine runs forever if and only if every finite rank m of every test word satisfies m + 3 > 3 × 2ⁿ.

**What remains to prove** is this strict lower bound for all n, or a single counterexample. An early C answer also suffices to prove a halt, even if the exact equality occurs at another index. Tests at a finite set of indices leave the decision open.

## A small example

Run `python3 rank.py 12`. At n = 2 the input in tape order is `001100111`. It gives 65 successful reads and then C. The target at that index is 9.

| n | Target | Finite rank on the blank-start test |
|---:|---:|---:|
| 0 | 0 | No finite rank |
| 1 | 3 | 9 |
| 2 | 9 | 65 |
| 3 | 21 | 77 |
| 4 | 45 | 93 |
| 5 | 93 | 413 |
| 6 | 189 | 765 |
| 7 | 381 | 85,245 |
| 8 | 765 | 6,141 |

Rank falls sharply from n = 7 to 8. A monotone growth argument for the values in this column would fail. On a [constructed tape with seven blocks](https://github.com/BGGBacioiuC/bb6-151599-returns/tree/05075832e31a74b35b073bba05ac2513a7f269a2/falls), the analogous test at index seven gives exactly 381. That tape really does halt. It is a different starting condition.

## Two rules on binary words

Here a word is printed in tape order and the **rightmost bit is processed first**. Appending a bit b represents the two cells b1. Two leading pairs of ones next to the blank tape on the left are implicit. Thus the empty word ε with E on the first blank to its right is the actual configuration after nine transitions from blank. The test words are arithmetic inputs. They need not occur as tapes in the run.

Read and Ask give pairs consisting of an answer and a new word. The answers are tags, independent of the raw machine state names. The table defines finite derivations, with no totality assumption.

| Query | Previous result needed | Answer and output |
|---|---|---|
| Read(ε) | | A, `1` |
| Ask(ε) | | B, `1` |
| Read(x0) | | A, x1 |
| Read(x1) | Ask(x) = B, y | A, y00 |
| Read(x1) | Ask(x) = G, y | A, y001 |
| Read(x1) | Ask(x) = E, y | C, y |
| Ask(x0) | Read(x) = A, y | B, y |
| Ask(x0) | Read(x) = C, y | E, y11 |
| Ask(x1) | Ask(x) = G, y | B, y01 |
| Ask(x1) | Ask(x) = E, y | G, y |
| Ask(x1) | Ask(x) = B, y and Read(y) = C, z | G, z11 |
| Ask(x1) | Ask(x) = B, y and Read(y) = A, z | E, z1 |

## Why the target has that form

Write H(x) for x0011. One whole round T(x) takes Read(x1) = A, y to y1. A C answer here reaches the actual halting state. Ask(H(x)) answers G with output y exactly when T(x) = y. Whenever T(x) completes, T(H(x)) = H(T(x)). If T(x) would halt, adding a block can change the outcome.

Write p for rank. If Ask(x) gives G with result y, then p(x1) = 2p(y1) + 3, with either side finite exactly when the other is. The reason is that three reads on x1 give y101. Then every two reads on a word ending in 01 simulate a single read on the prefix above 01.

If n rounds from x finish at y, these identities imply

```text
p(Hⁿ(x)1) + 3 = 2ⁿ × (p(y1) + 3)
```

with the same convention about finite ranks. At a halt the read on y1 gives C immediately. Setting p(y1) = 0 gives the exact target. Conversely, an early enough C on a test word implies an actual halt. The proof peels off one block and checks whether a round on the unpadded input can finish or must already halt. This step matters because an input padded with extra blocks can continue after the original would halt.

## Proof map and replay

- [Digits403.lean](Digits403.lean) defines the table and proves unique results. Lean stores the rightmost bit at the front of a list.
- [Tape403.lean](Tape403.lean) checks every query against the underlying transition table, including the two implicit pairs. The right side beyond a visit is arbitrary.
- [Iterates403.lean](Iterates403.lean) and [Challenge403.lean](Challenge403.lean) connect the padded tests, suffixes and actual rounds.
- [Progress403.lean](Progress403.lean) handles unfinished calls. For any requested step budget, each query either has a derivation or its pending visit supplies that many safe transitions. This proves an actual halt always yields a finite witness.
- [Rank403.lean](Rank403.lean) proves the two equivalences, the scaling identity and the rank recurrences used by the small evaluator.

Run `sh verify.sh` with Lean 4.34.0, leanchecker, Python 3, curl, and shasum or sha256sum. The optional first argument is a local checkout of the [pinned upstream repository](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/tree/65aa9e27e6fd9b14d4f0ff4adc15b7521c5d63b0). The script checks source hashes, compiles in a fresh directory, rechecks all ten modules with leanchecker and runs `python3 rank.py --check`. The two main theorems use only `propext` and `Quot.sound`. See [the transcript](verification.txt).

The Python program compares the fast recurrence to literal reads, checks the constructed halting example and compares entire tapes against a direct simulation from blank through the first three million transitions. These numerical checks are separate from the proof. A failed computation or an exceeded resource bound is inconclusive.

## Background

This uses the pair interpretation and builds on the study of visits and block depletion by [fractal-geometry-explorer](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/4d73de3d2b3749b67ec00cc642408c20356b06d4/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/README.md), including the [round analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/692). Google DeepMind's [Cryptids](https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_1RC0LD_1LBHHH_1RA1LD_1RA0RF_1RE0LC.lean) gives a segmented reduction for this table. Only the raw machine and TM semantics enter the Lean imports from upstream. This work was developed with AI assistance. No priority claim is made.
