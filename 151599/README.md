# BB(6) #403 · Machine 151599 · NON-HALTING

```text
1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC
```

**Non-halting, proved in Rocq.** Starting in state A on an all-zero tape, this machine runs forever. It never takes its only halting transition, C reading 1.

> Thank you Petru Hlihor for telling me about BB Challenge! Result dedicated to you!

**Recommendation.** Remove this representative from the BB(6) holdouts once the maintainers verify the proof. The proof is in [BusyCoq PR #166](https://github.com/ccz181078/busycoq/pull/166). Official list changes are up to the maintainers.

| Identification | Value |
| --- | --- |
| bbchallenge ID | **151599** |
| Representative | **#403** in [mxdys’s 465-machine list of 25 December 2026](https://wiki.bbchallenge.org/wiki/Holdouts_lists#BB(6)), counting from one |
| Machine | Six states, two symbols, two-way infinite tape |
| Verification | Coq 8.20.1 checks the complete theorem, including the two finite computations. `Print Assumptions` reports `Closed under the global context`. |
| Scope | This one representative. The value of BB(6) remains undetermined by this result. |

[Rocq theorem](../rocq/SuffixReturn.v) · [Verification transcript](../rocq/verification.txt) · [Earlier argument](../loop/) · [Direct replay](../loop/DirectLoop.c) · [Lean theorem](../loop/Repeat403.lean) · [Lean transcript](../loop/verified.txt) · [Finite replay transcript](../loop/clipped.txt)

## Why it cannot halt

After **10,090,991 arithmetic rounds** from blank, the machine has 2,940,422 blocks in reserve. The checker keeps just the last 3,000 bits of the active word and three blocks. It aborts if it tries to read outside that word or spend a block it lacks.

The next **13,969,659 rounds** return the same 3,000-bit ending and add **4,066,556 blocks**. That is enough for the proof. The [instrumented C replay](../loop/clipped.txt) also measured a maximum reach of 618 original bits and a minimum reserve of one block.

The next pass therefore starts with the same bits it needs and more than enough reserve. Anything farther back on the tape is irrelevant to this pass. Induction repeats the argument forever. Each arithmetic round advances the original Turing machine by a positive number of steps.

![The 3,000-bit ending before and after the segment. Only the last 618 bits were exposed.](return.png)

## Verify the complete proof

With Git, Make, Coq 8.20.1 and a SHA-256 utility installed, run the following in a fresh directory.

```sh
git clone https://github.com/BGGBacioiuC/bb6-151599-returns.git
cd bb6-151599-returns/rocq
sh verify.sh
```

[The replay](../rocq/) builds the pinned BusyCoq proof, checks the exact table and blank start, and runs `coqchk` on the proof and its dependencies. The conclusion is `M151599.nonhalt : ~ halts M151599.tm c0`.

## Earlier C and Lean checks

To reproduce the earlier numerical checks, run the following in a separate directory with Git and a C11 compiler.

```sh
git clone https://github.com/BGGBacioiuC/bb6-151599-returns.git
cd bb6-151599-returns/loop
cc -std=c11 -O3 Clipped.c -o clipped
./clipped > replay.txt
diff -u clipped.txt replay.txt
cc -std=c11 -O3 DirectLoop.c -o direct
./direct > direct-replay.txt
diff -u direct.log direct-replay.txt
```

Both comparisons should be silent. [Clipped.c](../loop/Clipped.c) discards the higher prefix and surplus blocks. [DirectLoop.c](../loop/DirectLoop.c) keeps the entire word and reserve from blank. These two C runs share the same digit rules and cannot rule out a shared implementation error. [JetCycle.cpp](../loop/JetCycle.cpp) checks the return using a different grouping of moves. The counts below are arithmetic rounds.

| Round | Active bits | Reserve |
| ---: | ---: | ---: |
| 10,090,991 | 8,420,644 | 2,940,422 |
| 24,060,650 | 20,093,738 | 7,006,978 |

Run `sh proof.sh` from the same directory with Lean 4.34.0, leanchecker, curl and either shasum or sha256sum. [The theorem](../loop/Repeat403.lean) `Digits403.Loop.numerical_target` concludes `¬ H151599.HaltsFromBlank` **assuming the two finite witnesses**. Its axioms are `propext` and `Quot.sound`. That version relies on the C replay for its witnesses. The complete Rocq proof above checks both computations directly.

## Transition table

| State | Read 0 | Read 1 |
| --- | --- | --- |
| A | 1RB | 1RE |
| B | 1RC | 0LD |
| C | 1LB | halt |
| D | 1RA | 1LD |
| E | 1RA | 0RF |
| F | 1RE | 0LC |

The [pinned machine definition](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/65aa9e27e6fd9b14d4f0ff4adc15b7521c5d63b0/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/lean/Machine.lean) specifies the table and blank start. See the [proof notes](../loop/README.md#cross-check) for earlier work and credits. Developed with AI assistance. No priority claim is made.
