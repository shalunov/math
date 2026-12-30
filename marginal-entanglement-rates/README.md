# What the Lean proof covers

[![Palomar preflight passed](https://img.shields.io/badge/Palomar%20preflight-passed-2563eb)](https://github.com/shalunov/math/actions/runs/49857626377/job/153633735970)

Can a network of laboratories produce more copies of a pure entangled state
if each copy need only look right on its own? **No.** Even if the laboratories
meet the accuracy requirement only on average and the copies may have
arbitrary correlations, the entire output can be made close to a tensor
product at the same asymptotic rate. The starting state can be mixed. The
target need not connect all laboratories.

This answers the question following Proposition 4 of
[Ganardi, Kondra and Streltsov](https://arxiv.org/pdf/2305.03488v2#page=11)
([first version, after Proposition 6](https://arxiv.org/pdf/2305.03488v1#page=9)).
The proof ends in [TreeStockProof.lean](TreeStockProof.lean).
This is the first equality in Theorem 1 of the manuscript, with its
average-error and all-block-length assertions.

## Two verification targets

* `Marginal.Trees.pure_target_rates` identifies four sets of achievable rates:
  whole-product trace distance, maximum single-output trace distance,
  average single-output trace distance, and average infidelity.
* `Marginal.Trees.pure_target_all_lengths` upgrades the last criterion, even
  with a witness at only one block size for each tolerance, to whole-product
  accuracy at **every sufficiently large input size** for each tolerance.

Both are pointwise in the real rate. Given any positive accuracy ε and rate
slack η, the hypothesis asks for one finite protocol on n ≥ 1 independent
inputs with m ≥ 1 outputs, m > (r − η)n, and the indicated error ≤ ε.
The proof constructs such whole-product outputs for every sufficiently
large n. In particular it covers arbitrarily slow convergence of marginal
accuracy. No choice of extended-real convention is needed when the supremum
is infinite. The intermediate `pure_target_production` also gives simultaneous
arbitrary lower bounds on both input and output block lengths. The inputs and outputs are density
matrices on arbitrary finite products of finite local bases. The error test
`close ρ σ ε` says that every effect between zero and the identity has
expectations differing by at most ε. This is the operational definition of
trace distance, with the half-trace-norm convention. Each tolerance is
strictly positive, so replacing a non-strict error bound by a strict one does
not affect achievability.

## The physical model

`Dialogue` is an inductive family of finite protocols. Its only steps are
termination and a round of local Kraus instruments whose outcomes are
announced classically. The next protocol may depend on the entire announced
outcome. Kraus operators obey a local completeness identity. The output is
the sum over *all* branches, including failure branches. A laboratory can
leave its register untouched while another operates. Local bases and ancillary
dimensions can change at every step. No quantum communication, shared
entangled resource or catalyst is supplied in the definition of `native`.

## Proof map

1. The `Repair*` modules develop a sparse-error correction
   procedure using coherent searches on small groups of output registers.
   Random grouping isolates most defects and successive rounds suppress
   collisions. The estimates do not assume that errors at different sites
   are independent.
2. The `Seed*` and `Bell*` modules extract noisy pairs of qubits from
   a fixed accurate block. The target determines a graph of usable pairs.
   Local filters, restart, randomization and two binary syndrome measurements
   supply almost perfect Bell pairs along its edges.
3. The `Rate*` modules and the beginning of `TreeStockProof` factor the target over connected
   components, budget all source copies, and combine the repair estimate
   with the error of the entire Bell stock. The seed block is fixed **before**
   the higher-accuracy bulk block is chosen. No convergence rate for the
   input witnesses is required.
4. In `TreeStockProof`, `Marginal.Wire` turns an ideal repair into a routed
   script. The successful action is proved exact on a clean stock. The
   script is trace preserving even off that part of the mixture.
5. `Marginal.Trees` implements the script by finite classical transcripts. Every qubit in
   transit is teleported through reserved slots. The operator identities hold
   for arbitrary reference systems. The implementation has no access to the
   hidden error labels of the stock.
6. The final section realizes the stock itself from
   input copies, charges every use, and assembles the native protocol.
   Padding with discarded inputs converts a fixed-stride construction into
   an all-length statement.

For an audit of `TreeStockProof.lean`, begin with `AtRate` and the four
errors, then `Round`, `branchOf`, `announce`, `Dialogue`, and `native`.
`exact_native` identifies the stock-accounting notation with that direct
definition. `execute_paid`, `inventory_unique`, and `decode_tree` check
the decoder and its resource budget. `attempt`, `heralded`, `inspect_local`,
`local_code`, `Spins`, and `stock_cost` account for the resource supply.
`native_output` joins those pieces without an implementation premise.

The paper also discusses catalysts. The passage from exact catalytic return
to the marginal rate uses an external result,
[Ao, Philip and Streltsov, Corollary 2](https://arxiv.org/pdf/2611.06573#page=3).
That passage, the approximate catalyst-return theorem, and the
sublinear quantum-communication rate comparison in Theorem 4 are
**not** among the two verification targets. The checked operational
model uses only finite, finite-outcome LOCC protocols, without supplied
quantum communication or entanglement. Neither target asserts an
analogous theorem for arbitrary mixed output states.

## Replay

Use Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
In the project directory run `sha256sum -c PROOF-SOURCES.sha256`,
`lake exe cache get`, then `lake build MarginalRatesChallenge TreeStockProof`.
Run `lake comparator --config comparator.json` in a compatible sandbox.
The files under `verification/` record the original proof archive build at
[`92bcf3483005aedc3ebdbe81a2e7195be12d106b`](https://github.com/shalunov/math/tree/92bcf3483005aedc3ebdbe81a2e7195be12d106b/marginal-entanglement-rates/lean).
All 57 source hashes in [`verification/record.json`](verification/record.json)
match the original sources at that revision (then under `lean/`). They
are historical receipts, not checksums of the current public-module
sources. All 57 current source hashes instead match
[`PROOF-SOURCES.sha256`](PROOF-SOURCES.sha256).

The [hosted Palomar preflight](https://github.com/shalunov/math/actions/runs/49857626377/job/153633735970)
passed both targets in [`comparator.json`](comparator.json) at
[`cd7d9a91b68d8ea65efe3fcd475d9df686164977`](https://github.com/shalunov/math/tree/cd7d9a91b68d8ea65efe3fcd475d9df686164977/marginal-entanglement-rates).
All 62 current Lean, comparator, toolchain and Lake configuration file
blobs were compared with that preflight revision and are identical.
This verifies the provenance of the existing check without running a
new Lean replay.
