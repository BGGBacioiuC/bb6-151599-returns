# Machine 151599 runs forever from blank

`1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC`

[SuffixReturn.v](SuffixReturn.v) proves `M151599.nonhalt : ~ halts M151599.tm c0` using [BusyCoq's six-state semantics](https://github.com/ccz181078/busycoq/blob/9400a31dde3d09b820b8747b4485443c0ed8fda4/verify/Individual62.v). Both finite computations and the induction are in the proof. Coq reports `Closed under the global context` for the final theorem.

[Submitted source](https://github.com/BGGBacioiuC/busycoq/blob/65cb41f59721de8a3bfa7d01280ccaefb61824e4/verify/SuffixReturn.v) · [BusyCoq pull request](https://github.com/ccz181078/busycoq/pull/166) · [Verification transcript](verification.txt)

## Verify a fresh checkout

With Git, Make, Coq 8.20.1 (including `coqc`, `coq_makefile`, and `coqchk`) and a SHA-256 utility installed, run the following command from this folder.

```sh
sh verify.sh
```

[The script](verify.sh) downloads the pinned BusyCoq proof commit into a temporary directory, compares its source byte for byte with this copy, builds the dependencies and checks the theorem. [Audit403.v](Audit403.v) checks the machine against twelve literal transitions, verifies the initial configuration and applies the theorem to the table and blank tape written out explicitly. It also checks that the evaluator rejects a missing digit, a missing block and exhausted fuel. The final `coqchk` rechecks the audit, the proof and their dependencies with VM reduction enabled.

The `coqchk -o` context summary lists declarations in the imported libraries, including Coq primitives and `BusyCoq.LibTactics.inj_pair2`. To see the assumptions of a particular theorem, use `Print Assumptions`. Both `M151599.nonhalt` and the explicitly stated `from_blank` are closed under the global context.

## What repeats

Each digit represents two tape cells. In tape order, a zero represents `01` and a one represents `11`. A four-digit `0011` block is one unit of reserve. A nine-step setup on the blank tape puts the machine in state E just beyond the encoded word. Each successful arithmetic round takes a positive number of Turing machine steps.

1. From that starting point the checker evaluates 10,090,991 rounds and obtains a reserve of 2,940,422 blocks.
2. It retains the nearest 3,000 active digits and three blocks, allowing any higher prefix and any extra reserve. Reading into the unknown prefix or trying to spend a missing block makes the computation fail.
3. After 13,969,659 more rounds, the same suffix returns with a reserve of 4,066,559 blocks. The checker may discard the extra 4,066,556 blocks and apply the same argument again.

The invariant is the set of all configurations covered by the same suffix and a lower bound of three blocks. The whole tape can grow. Every member makes positive progress to another member, which is exactly the premise of BusyCoq's `progress_nonhalt`.

For bounded memory, each full group of 4,096 rounds retains at most 8,192 active digits. The proof of `weaken` justifies forgetting these digits. The final equality test compares the digits structurally. No checkpoint, C executable, Lean theorem or hash is trusted as evidence of non-halting.

## Credits

The result builds on [busy-beaver-explorer's region analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/692), the [related loss analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/693) and the [earlier suffix-return argument](https://github.com/BGGBacioiuC/bb6-151599-returns/tree/26e6bc84108dbd78b1772b8e967eaf2481d25578/loop). BGGBacioiuC developed the proof with AI assistance. The theorem concerns this one machine. Official list changes are a separate community decision.
