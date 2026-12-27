# Eight consecutive losses on a constructed tape for BB(6) machine 151599

**The blank-tape problem remains open.** The same 251-pair region produces two different outcomes depending on the starting reserve. The result rules out a universal safety guarantee based only on seven blocks and the usual `111` left end. It makes no claim that the blank run can reach this region.

| Initial reserve | Result checked in Lean 4.34.0 |
| --- | --- |
| 20 | Eight successive round ends with 19, 18, 17, 16, 15, 14, 13 and 12 blocks by transition 255,814 |
| 7 | State C reads 1 after exactly 249,109 defined transitions. The attempted undefined transition is step 249,110 under the Busy Beaver convention. |

The full table is `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC`. In pair notation a bit `b` stands for the two tape cells `b1`. The region below is in physical order and already includes the leading `111`.

```text
11100000010000000001010000000100011000011000001011100000001000011100101010000010001000000001111001100111100110101010101100101101101000101110111101100100011000011000110100000101010100101000000000001011011100101010100000111001111010001010111010111011001
```

Append `0011` repeated 20 or 7 times, still in pair notation. Each copy occupies eight cells, `01011111`. Leave the rest of the tape blank and start in state E on the first cell to the right of the written word. At the end of each round the machine is in E with blank tape ahead, four cells farther right. The reserve is the maximum number of contiguous copies of the block ending there.

## Independent checks

- Run `python3 replay.py` for direct cell-by-cell replays. The rows of [regions.txt](regions.txt) give the target number of losses, the region **without** its initial `111` and the transition count to C1 with one fewer starting block than the target. For every row, the first test uses 20 blocks.
- Run `sh check.sh` for the kernel checks, with the same prerequisites and optional offline checkout as [the main verifier](../README.md#replay). It rebuilds the pinned raw machine semantics from source and checks both Lean certificates in a fresh directory. See [the transcript](verification.txt).
- Run `sh run.sh` to repeat the search with Python 3 and a C++17 compiler. The search uses floating-point scores to prune branches, so its choices may vary. Only the resulting tapes enter the independent checks.

[WBase.lean](WBase.lean) defines the start, the checkpoint condition and the connection between finite lists and the two infinite half-tapes. Its binary literal is the region printed above. It reads low bits first because the list for the left side begins at the head. [Witness20.lean](Witness20.lean) proves `Witness403.K20.eightLosses` at nine checkpoints including the start. At each one the theorem checks state E, an empty right list, the exact length of the left list and the maximal number of terminal blocks. [Witness7.lean](Witness7.lean) proves `Witness403.K7.time_to_C1` and `Witness403.K7.unsafeSeven`. Each interval covers at most 2,050 transitions and is evaluated by Lean's kernel. Neither theorem assumes a rule about the irregular region. The proof does not depend on the search code.

## How we found the region

The starting point was fractal-geometry-explorer’s [analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/165ed9692679bd86fcbb301f1f27f568e918ed87/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/README.md), [pair transducer](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/165ed9692679bd86fcbb301f1f27f568e918ed87/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/region/falls.py), [search](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/165ed9692679bd86fcbb301f1f27f568e918ed87/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/region/fallsearch.cpp) and [Lean example](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/165ed9692679bd86fcbb301f1f27f568e918ed87/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/lean/FallTape.lean). Their [27 December status](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/165ed9692679bd86fcbb301f1f27f568e918ed87/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/status.json#L104-L133) reports a region producing five successive losses, an unsuccessful search for six, and a finite approximation that allows eight. Here the eight-loss example is a concrete tape, verified against the raw transition table. We make no priority claim. AI assistance was used.

A cut through the row of pairs records each trip into the region on its left and the state in which the head returns. We encode D to E, D to B, B to E and B to B as 0, 1, 2 and 3. One pair acts as a transducer, converting a sequence of visits from its right into a sequence of calls to its left.

[targets.py](targets.py) works backwards from the rightmost four pairs `1001` after the last loss. It moves the cut over the newly added pairs and the initial blocks. At each position it filters possible histories with the left-side automaton. It represents the finite set of histories by an acyclic deterministic automaton, merging states that accept identical continuations. For eight losses, 2,713 states encode 6,934,200 candidate histories.

[search.cpp](search.cpp) extends the cut over the unknown region, trying either initial bit at each position. It ranks candidates by length and by estimated answer probabilities. It keeps several groups of similar depth so a short history cannot crowd out every longer one. When the automaton accepts the empty history, the program reconstructs the region and sends it to the replay. A failed search would be inconclusive.
