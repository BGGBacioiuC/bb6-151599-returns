# A return program for BB(6) machine 151599

**New computer-assisted nonhalting argument, awaiting independent review.** [The repeatable segment](loop/) returns after 13,969,659 arithmetic rounds with 4,066,556 more blocks. The existing Lean proofs connect the arithmetic to the original machine. The new finite calculation is checked in C and has not yet been certified in Lean. The earlier conditional approaches below remain available for comparison.

The number **#403** refers to line 403, counting from one, in [mxdys’s list of 465 representatives dated 25 December 2026](https://wiki.bbchallenge.org/wiki/Holdouts_lists#BB(6)). Use the full table to compare results across lists.

The machine `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC` has bbchallenge ID 151599. [Returns.lean](Returns.lean) proves `H151599.HaltsFromBlank ↔ Returns403.Fails Returns403.seed`. This equivalence has no assumption about a reserve, a minimum word length or an eventual return. A decision needs a proof of one side or its negation.

## A sufficient rule at low reserve

The [three-unit test](low/) discards all surplus above three. When a loss takes this smaller balance from one to zero, two particular word endings force two gains before the next possible loss. Lean proves that if those endings cover every such event, the machine never halts. [The proof](low/Low403.lean) leaves that premise open. The [experiment](low/long.txt) observed 415 such events in 80 million compressed rows from blank, all covered. A third ending would require further analysis.

## A restriction on losses

The [two-phase calculation](phase/) tracks a word and a reserve. Lean proves that a halt from blank is equivalent to reaching the pending phase with zero reserve. It also rules out every base parameter ending in `101100111`. One [constructed example](phase/Example403.lean) with that ending runs out of reserve in three rows. The [replay](phase/verification.txt) checks the proofs and simulates both the constructed tape and the blank start. A bound for all reachable words remains open.

## A parity test

The [signed criterion](signed/) starts with the binary word 1001110 (78). Each even word adds one and each odd word subtracts one. [Lean proves](signed/Signed403.lean) that the machine halts exactly when some finite prefix has more odd words than even words. The missing step is to settle that prefix condition.

## An equivalent inequality

The [finite rank criterion](rank/) gives another way to settle the same machine. Start with `(0011)^n 1` and count successful reads before the first C answer in the word calculation. The machine runs forever exactly when every finite count m satisfies **m + 3 > 3 × 2ⁿ**. [The Lean proof](rank/Rank403.lean) covers unfinished calls as well. The bound for all n remains open.

## A test for proposed safety rules

The [eight-loss example](falls/) uses a constructed tape for this same table. From 20 blocks, the machine loses one block in each of eight rounds. From seven blocks with the same region, it halts. A rule for the blank run has to allow for this behavior on other starts or prove that its hypotheses exclude them. The search, raw replays and Lean certificates are in [falls/](falls/README.md).

## The program

Start with operation B, an empty stack and an empty input. Below, C, E and D stand for the bit strings `11`, `1010` and `101000` respectively. The empty input represents `01` followed by blank tape. The operation and input letters are symbols in the program, separate from the machine states.

Read the row for the active operation and take the first input letter off, if any. Apply the specified replacement. In word notation the rightmost operation runs first.

| Operation | C | E | D | Empty |
| --- | --- | --- | --- | --- |
| J | E | C B | C C U | C C C |
| B | D | J J B | C B U | C D |
| U | J J J | C C U | C C J J J | halt |

For example, B acting on D asks U to process the remaining input. B then acts on that result and C goes in front. Operations can leave further work pending. When all the pending work finishes, B starts again on the current word. The definitions `pop`, `go` and `seed` specify the order. The single failure is U on an empty input, whatever is still on the stack.

## Try the first ten steps

Run `python3 trace.py 10`. The two strings have their next letter on the left. A dash means empty. The first few program steps are

```text
   n  op  pending                 input
   0   B  -                       -
   1   B  -                       CD
   2   B  -                       DD
   3   U  BC                      D
   4   J  JJCCBC                  -
```

At step 3 the active operation is U with a D still available. At step 4 the input is empty, but the operation is J. Neither state triggers the failure. Program steps and raw tape steps have different counts. The Python example is for exploration. The theorem concerns the Lean definitions.

## Why this matches the machine

The raw machine reaches the entry configuration in 59 steps. `Left` is an inductive description of the tape to the left of the head. It records how to resume pending work after the current operation returns. `dispatch` and `advance` check the local tape transitions. Each successful program step consumes a positive number of raw transitions. The failure branch reaches the raw C1 halt. Induction on a finite failure trace gives one implication. For the other, `cover` shows that either the program fails or it can account for any requested number of raw transitions. This argument also handles computations in which a call never returns.

## Replay

From a checkout, run `sh verify.sh` with Lean 4.34.0 and leanchecker on the path, plus Python 3, curl, and either shasum or sha256sum. The [toolchain file](lean-toolchain) selects Lean 4.34.0 for elan. An optional first argument points at a local checkout of the pinned upstream tree. The script checks source hashes and rebuilds in a new directory. [The transcript](verification.txt) includes the kernel replay and the assumptions of the equivalence, `propext` and `Quot.sound`.

## Background and scope

The transition table and raw semantics are from [fractal-geometry-explorer’s pinned repository](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/tree/65aa9e27e6fd9b14d4f0ff4adc15b7521c5d63b0/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/lean). Its [analysis of 151599](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/010775213318bb1d7183d94a685a2ab1ab5b6f7b/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/README.md) studies visits and block depletion. Google DeepMind’s [Cryptids formalization](https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_1RC0LD_1LBHHH_1RA1LD_1RA0RF_1RE0LC.lean) provides a segmented reduction for this machine.

Thanks to dyuan01 for the observation about exits through state D and to mxdys for the [longitudinal acceleration approach](https://wiki.bbchallenge.org/wiki/TMBR%3A_February_2026). This project was developed with AI assistance. We make no priority claim. The replay uses the upstream raw transition semantics and machine definition. It does not import a prior decision for this machine.
