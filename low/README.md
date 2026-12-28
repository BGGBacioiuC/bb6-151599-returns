# A three-unit reserve test for #403

**Open.** This is a sufficient condition for nonhalting of `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC` (151599). No proof yet excludes every failure of the condition.

## The remaining test

[Low403.lean](Low403.lean) proves `nonhalt_of_low_rule`. Every time a p row of the capped counter takes the balance from one to zero, does its **output** have one of the following endings? Read the rightmost bit as the low bit.

| Low bits | Observed cases | Forced rows if completed | Net gain |
| --- | ---: | --- | ---: |
| `00101001011001001001` | 405 | qhgc | 2 |
| `011001010010110111111001101001110111000010011110100001` | 10 | qhhgc | 2 |

The Lean theorems [Filter.two_gains](Filter403.lean) and [Recovery.two_gains](Recovery403.lean) work for every higher prefix. In both paths the balance stays level until g, then gains once on g and once on c. A finite failing computation cannot get trapped partway through either path. [SeedLow.lean](SeedLow.lean) supplies the initial computations while the machine first has zero balance. The proof of the sufficient condition keeps `LowRule` as an explicit premise. A third ending would invalidate this rule and could still be safe.

The full replay and the shorter 2.4-million-row test run separately. The finite sample is checked by `python3 lows.py`. It reads the same bit strings directly from the Lean definitions. [lows.txt](lows.txt) records the zero-based row, last 62 bits of the output, last 13 labels, actual recovery, and a preliminary classification. The script reclassifies every record from its bits. The observed final gain in the recovery table below remains empirical. No universal classification of all low points has been proved.

## Why three units would suffice

Use the [two-phase rows](../phase/README.md) starting at B[40345]. In B the balance is m, in P it is m − 1. Start a second counter at zero. Apply the same rows and throw away every gain above three units of balance. In the actual block count this means a cap of 3 in B and 4 in P. Only a p row from P with one remaining block can take this counter below zero. Call such a situation a threat.

[Guard403.lean](Guard403.lean) proves that excluding all threats implies that the machine cannot halt from blank. Each genuine row can be copied at any lower, still safe reserve. Inductively the second counter stays below or equal to the true one. The converse is unnecessary. A threat on this counter might merely spend a unit that was discarded. The finite control still reads an unbounded word.

The same file proves that a q row cannot be followed by u or by h,u. More generally, if h is followed by u then h must use an even A answer and its entire output parameter has the form W(H(I f)). This exclusion holds for every higher prefix.

## Experiment from blank

[The long run](long.txt) covered 80,000,000 compressed rows, including 3,751,573 losses. At the first loss, row 36 counting from zero, the true balance went from 26 to 25. The largest fall from a preceding high was three. All 415 first arrivals at that depth returned to their preceding high without another loss.

| Path to the drop | Count | Path back to the high | Count |
| --- | ---: | --- | ---: |
| ppqhhchupp | 394 | qhgcg | 395 |
| ppqghupp | 11 | qhgcv | 10 |
| ppqhcupp | 10 | qhhgcv | 10 |

The two histograms are independent. Each drop has four p losses and one gain. There were 287 pairs of consecutive losses in the loss sequence with intervening neutral moves. The first is pqhhsp at rows 366568 through 366573. Counting only runs of adjacent p letters would miss this case.

The checker also tests a stronger rule. Write down the total positive gains between successive p rows, with a worth two. Delete all gaps equal to one. After two consecutive zeros the next retained gap, if any, must be at least three. In this experiment each zero pair was followed by enough gains. The control string `ppgppggp` distinguishes this rule from the three-unit bound. It is an abstract accounting test. Separately, a constructed B input actually takes `bpppppq`, showing that arbitrary input words can break the bound. There is no assertion that this constructed input is on the blank orbit.

## Replay

Run `sh verify.sh` for 2,400,000 rows or `sh verify.sh --long` for the full experiment with a C++17 compiler. [Words.hpp](Words.hpp) computes the arithmetic directly on binary words. On the first 2,400,000 rows, [Jsim.hpp](Jsim.hpp) and [Canon.hpp](Canon.hpp) independently compute each label, phase and block count with a six-state stack over base-four digits. The comparison checks those three quantities, leaving the full high words in their respective encodings. The initial typed stack uses marker 39 followed by digits 12121. [lows.cpp](lows.cpp) makes a second pass to save a word ending at every three-unit fall. Both implementations are experimental. These counts do not extend a formally verified raw-step bound.

Run `sh proof.sh` with Lean 4.34.0 and leanchecker for the conditional theorem and exclusions. It imports the pinned sources from the two-phase proof. [The clean transcript](verified.txt) records the kernel checks on 18 modules. The two replays are independent. The Lean proof does not rely on the C++ experiment. Relevant prior approaches include [the region analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/692) and [streak bounds](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/693). This work used AI assistance and makes no priority claim.
