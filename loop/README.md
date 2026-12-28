# A repeatable segment for BB(6) machine 151599, holdout 403

The [complete Rocq proof](../rocq/) now includes both finite computations and proves non-halting directly in BusyCoq. This folder preserves the earlier Lean and C argument.

**Computer-assisted nonhalting argument.** This is a finite replay followed by induction for the exact table `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC`. In this earlier version, C checks the finite replay and Lean checks the induction assuming that replay.

## Check the induction and the finite inputs separately

[Repeat403.lean](Repeat403.lean) proves `numerical_target`, which takes two finite statements as hypotheses and concludes nonhalting of the raw table. Run `sh proof.sh` with Lean 4.34.0 and leanchecker. [The transcript](verified.txt) rechecks all 12 modules. The theorem uses only propext and Quot.sound. Its two hypotheses remain external computational checks.

Run `cc -O3 -std=c11 Clipped.c -o clipped && ./clipped` for exactly the two finite computations. [The output](clipped.txt) includes the 3,000-bit suffix in ordinary high-to-low order.

1. Compute 10,090,991 rounds from the empty word with zero blocks. Take the last 3,000 bits of the resulting active word and verify the block count of 2,940,422.
2. Keep just those bits and three blocks. Both empty-word branches now abort. Run 13,969,659 rounds. The stack never shrinks below 2,382 bits and the reserve never drops below one block. The final stack of length 11,676,094 again ends in exactly the original 3,000 bits, with 4,066,559 blocks.

Since the second calculation cannot use either empty-word rule, all its digit derivations are valid with an arbitrary higher prefix. In the formal interface, `Piece` expresses precisely this property. The C program does not build Lean proof terms for these two computations. The induction, the lift to arbitrary extra blocks, and the conclusion for the six-state machine are all proved in Lean assuming those inputs. The earlier conditional low-reserve hypothesis is unnecessary.

## Reproduce from the blank tape

Run `cc -O3 -std=c11 DirectLoop.c -o direct && ./direct`. The algorithm begins with the empty word and zero blocks. It does not import a checkpoint. [direct.log](direct.log) gives the result.

| Completed arithmetic rounds | Active word length | Number of blocks |
| ---: | ---: | ---: |
| 10,090,991 | 8,420,644 | 2,940,422 |
| 24,060,650 | 20,093,738 | 7,006,978 |

Across those 13,969,659 rounds the block count never fell below 2,940,420. The deepest read into the starting word reached just 618 bits, measured by counting every pop, including temporary pops within nested calls. The final 3,000 bits match exactly at the two boundaries. The gain is 4,066,556 blocks.

## Why this proves nonhalting conditional on the finite replay

Write H for appending 0011 on the right, and represent a complete arithmetic word as a finite active word x followed by m copies of H. Start with x empty and m zero. The query `ask` returns the B, G or E answer on x with output y. The finite answer rules are exactly those of [Digits403.lean](../rank/Digits403.lean), with the low bit at the right.

* On B set x to y followed by 001, leaving m unchanged.
* On G set x to y and increment m.
* On E require m positive, set x to y followed by 1101001 and decrement m.

These are [Signed.tb, Signed.tg and Signed.te](../signed/Signed403.lean) lifted by [lift_blocks](../rank/Iterates403.lean). They describe a genuine T step with all the blocks present. [The existing tape proof](../rank/Challenge403.lean) translates any finite chain of T steps into at least that many ordinary steps from blank, starting with the nine-step setup. It makes no totality assumption about later queries.

Let s be the common 3,000-bit ending. Replace the higher prefix of the starting word by any prefix, and add any nonnegative number of blocks. Every operation of the recorded segment can then be replayed. Induct on the primitive operations of the two mutually recursive routines. A pop reads only the known suffix or a bit written later, since at most 618 old bits are exposed. The empty-word branch is never reached. All decisions and writes stay identical and the block counts retain their initial offset. Hence no E call can run out. The new word again ends in s, and the segment has added 4,066,556 blocks. Induction on the number of segments now gives arbitrarily many ordinary steps from blank. Determinism precludes halting.

## Cross-check

The original discovery was made in the two-phase arithmetic. Compile `c++ -O3 -std=c++17 JetCycle.cpp -o cycle` and run `./cycle 5507846 7626203 3`. [cycle.log](cycle.log) records the first return after 7,626,203 compressed rows and two more repetitions. In those coordinates 617 bits are exposed and at least 89,016 match at the first return. The block gain is identical. The direct checker above uses neither the compressed phase rules nor their seed.

This work used AI assistance. The upstream machine semantics and D/E region analysis are by the [busy-beaver-explorer contributors](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/692). Related work includes [streak analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/693) and [the Cryptids segmented reduction](https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_1RC0LD_1LBHHH_1RA1LD_1RA0RF_1RE0LC.lean). No priority claim is made.
