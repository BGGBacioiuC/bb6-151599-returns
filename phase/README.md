# Two phases for BB(6) machine 151599

**The decision remains open.** The blank tape reaches a halt exactly when the pending phase can be reached with zero blocks. [Phase403.lean](Phase403.lean) proves this equivalence for `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC` and proves a restriction on one way to lose two blocks.

## What has to happen before two losses

Suppose a reachable B state can take the specific entry `s` and then two consecutive `p` moves according to the word rules, ignoring the available balance. Then the preceding row exists and **must be g**. It contributed one block. The B parameter must be `J f`, and both G(f) and G(G(f)) must have finite answers. This rules out the pattern from every reachable B state with zero blocks. The gain covers one of the two losses. The other still draws on the earlier reserve.

This restriction is [double_requires_gain and no_double_at_zero](Phase403.lean). Neither theorem uses axioms. The proofs apply to arbitrary higher bits and do not assume that a search up to a chosen depth covers the orbit. They say nothing about two losses after entry `u` or `b`, or about losses separated by other moves.

## An unreachable way to run out

Take **B[43965339323187153255]** with one block. Its compressed path is s,p,p. The successive balances are 1, 1, 0, −1. A direct simulation on that constructed tape reaches the C1 halt after 52,945 transitions. Here the head starts in state E immediately to the right of the encoded word. This is a different initial configuration from the all-blank tape in A.

The last nine bits of the starting parameter are `101100111`. [excluded_suffix](Phase403.lean) rules out **every** B parameter with those nine bits, for every block count and every higher prefix. In particular any row that produced that ending would be g, and its C answer on a G output would have an impossible suffix. [Sample.witness](Example403.lean) proves both the constructed row failure and the blank-run exclusion with no axioms. The raw transition count comes from the Python replay.

Run `python3 phase.py` for the blank start, `python3 phase.py --sample` for this example and `python3 phase.py --check` to compare both against the raw transition table.

## What is left

[nonhalt_iff_reserve](Phase403.lean) gives the remaining question. For all words x and natural numbers m, does `Reached (.pend x) m` imply `0 < m`? A proof of this would establish nonhalting. A single derivation of `Reached (.pend x) 0` would establish halting. No bound on a finite sample settles the universal question.

## Reading the word rules

Words are written high bit first here. Lean stores the low bit first. Let I, P, R, Z, W, L and H append 1, 11, 01, 00, 001, 011 and 0011. Write J = P W, V = W R, F = P H P and T = I A I. Products act from the right. [Digits403.lean](Digits403.lean) defines the partial calls on a last bit. A and B on the empty word both give 1. Only completed calls count.

| Call | x0 | x1 |
| --- | --- | --- |
| A | I x | Z B x or W G x |
| B | A x | R G x |
| C | unavailable | E x |
| G | unavailable | E x or P C B x |
| E | P C x | I A B x |

Begin in B[40345] with m = 0. In B[x] the balance is m, in P[x] it is m − 1. Stop at P[x] when m = 0. In the table, K(w) converts to P[C w] if that call completes, or to B[I A² w] if those calls complete. The two labels on each K row correspond to those outcomes in that order. Distinguish the phases in brackets from the word calls B and P.

| Source | Row | Target | Change in m |
| --- | --- | --- | ---: |
| P[x] | p | P[W A J A G x] | −1 |
| P[x] | q | B[L R T P x] | −1 |
| B[x] | g | B[P C G x] | +1 |
| B[x] | h | B[I A² J A G x] | 0 |
| B[x] | u or v | K(E x) | +1 |
| B[x] | s or t | K(P C B x) | +1 |
| B[x] | a | B[E y] when E I x = W y | +2 |
| B[x] | b or c | K(P T y) when E I x = W y | +1 |

Only p reduces the balance. q, h, u, s and b preserve it. Each other row increases it. In Lean, `Row.us` combines the two answers to G I x. The predicate `Enter` in [Loss403.lean](Loss403.lean) selects precisely the s entry, and `Pay` defines the p update independently of the balance.

## How the proof connects to the tape

The first four applications of T to the empty word give H P 40345. B[x] stands for H^m H P x. In P[x] the current inner word has an E answer H P x. A spare H turns that answer into V F x and consumes one block. With no spare block, E is terminal.

For a finite failing computation, `Finish` records the number of T steps left. Every nonterminal row shortens it. `failureOfFinish` uses that decrease to obtain a finite row derivation. `Row.back` lifts failures in the opposite direction. This covers the case where some attempted word calculation never finishes. The statements `halt_iff_terminal` and `nonhalt_iff_reserve` use only `propext` and `Quot.sound`.

[Loss403.lean](Loss403.lean) first rules out s,p,p on all L and W endings. On a P ending it traces the inner C answer required by s through both losses. The only possible preceding row that can supply this ending is g, whose parameter has exactly the shape needed for the stronger J restriction.

## Replay and background

Run `sh verify.sh` with Lean 4.34.0, leanchecker, Python 3, curl and either shasum or sha256sum. The script accepts an optional argument pointing to a local checkout of the pinned upstream tree. It checks hashes, compiles in a fresh directory, prints theorem assumptions and runs leanchecker on all 14 modules. The Python check exercises all eleven labels, then replays the blank start and the constructed tape directly. See [the complete transcript](verification.txt).

The raw machine and semantics are from [the pinned upstream tree](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/tree/65aa9e27e6fd9b14d4f0ff4adc15b7521c5d63b0/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/lean). Relevant previous work includes [the region analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/692), [the search for streak bounds](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/693) and [Google DeepMind's segmented reduction](https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_1RC0LD_1LBHHH_1RA1LD_1RA0RF_1RE0LC.lean). The charges in this table group several arithmetic rounds. A p row is defined by this grouping. This work used AI assistance and makes no priority claim.
