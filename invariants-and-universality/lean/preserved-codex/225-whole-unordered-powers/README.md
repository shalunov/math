# Corollary 2.2.5 · Products of finite unordered powers

The result is in [IU225Printed.lean](src/IU225Printed.lean). Import `IU225Printed`. For every `IU823FO.Model` with its internal AD and every pair of original `IU225.ListCode` lists, the target orbit law is an RK image of the source exactly when the prescribed weights exist.

[Least-Supports.tex, lines 475–498](https://github.com/shalunov/math/blob/5c12dc559610b1ecbf2cbe8ceb9af5f542724ca9/invariants-and-universality/Source/Least-Supports.tex#L475-L498) · label `ls:cor:rweights` · Git blob `cc5914632bfe63be2cff27afa98e0d1dbfe70de7`, unchanged from manuscript revision `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`. The law is specified at lines 220–231 and 351–362, the matching argument at 407–464.

## Terminal statements

| Lean declaration in IU225 | Scope |
|---|---|
| `products_of_finite_unordered_powers` | Both directions with exact graph, all internal events, the directed Turing inequality, each zero/one/full contribution and all target totals displayed. |
| `printed_rweights_2_2_5` | The original `Plan` and `Weights` version. |
| `printed_numeric_2_2_5` | The original `RKImage` and `Numeric` version. |
| `rk_iff_match` | The full within-block permutation matching equivalence. |
| `roster_rweights` | Presentations of arbitrary internally countable domain names preserving occupied indices, lengths and parameters. |
| `printed_rweights` | Both pre-existing terminal propositions `Printed225 M ∧ PrintedNumeric M`. |

There are no support, matching, representative-selection, positivity-of-roster or standardness premises added to either terminal. The model's internal block lengths stay positive by the original definition. The two rosters may be empty, finite or countably infinite. The target total is a bijective count of the disjoint internal summands indexed by source and within-contribution position. There is no imposed uniform bound on sizes.

## Proof and scope

1. The [published §2.2.2 producer](https://github.com/shalunov/math/blob/5c12dc559610b1ecbf2cbe8ceb9af5f542724ca9/invariants-and-universality/lean/preserved-codex/222-whole-unordered-support/grid/src/IU222Printed.lean#L11-L30) gives both `FiniteSlices M` and `Unordered M` from the same internal AD. The proof consumes its two projections. The one-row projection is transferred by `singleton_typical_to_full`. An output degree failing to compute the sampled input must be in the fixed part. It therefore reappears on a full redraw event. Intersecting with the alleged full event of absence contradicts `inhabit`. This rules out the actual frozen section of an RK graph in `no_obstruction`, and then `no_blank` rules out an almost surely rootless target entry in any occupied block.
2. The incidence calculation uses the retained fixed pattern, including empty supports. With the exception removed, `positive_table` and `Data.marked` give `principal_of_ad`. Its two-draw test already uses the published native `IU225.AEToFull.native_pair_lowers` through `Necessity.nativeTwoReals`. It gives the common lower degree conclusion on this same law. No separate conditional two-draw input is needed. `Avoid.finish` eliminates the principal residual.
3. For the numerical route, the unordered projection supplies `singleMap_of_ad`, including the fixed contribution on the empty support. A failure of weights for an actual push would refute precisely that projection by the retained `failure_witness`.
4. The preserved block proof gives transitivity, the constant/injective dichotomy, exclusive nontrivial images, deduplication and exact counts. In reverse, the disjoint allocator and `receiver` descend to the actual orbits, and `Match.pushes` uses `Shuffle.transport` on all internal model events. The numerical converse uses `Shuffle.sufficient_numeric`. The general compact-group matching theorem is not a premise.

## Sources and checks

The archive contains one new production source and its [strict compiler receipt](receipt/IU225Printed.strict), [named kernel receipt](receipt/IU225Printed.kernel) and [axiom and statement audit](receipt/IU225Printed.axioms). The [summary](receipt/summary.log) binds hashes and tool versions. These are local stock Lean 4.35.0 checks. The Mathlib checkout is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`. No Mathlib imports are required.

The module table ([part 1](modules.tsv.part-001), [part 2](modules.tsv.part-002), [part 3](modules.tsv.part-003), [part 4](modules.tsv.part-004)) orders the complete project closure and gives direct imports, source hashes and local object hashes. The public providers ([part 1](public.tsv.part-001), [part 2](public.tsv.part-002); [reassembly manifest](ARCHIVE-DELIVERY.tsv)) are immutable paths in `shalunov/math` at `5c12dc559610b1ecbf2cbe8ceb9af5f542724ca9`. For an isolated rebuild, place each public source under its nominal basename in providers, compile in table order, then compile the local sources under the indicated roots. Expose a single object directory per provider in LEAN_PATH. The proof used 256 retained objects, including 22 local checkpoint modules. Only missing public providers were materialized. Exact shared sources were used throughout. The summary identifies any byte differences relative to reference build objects.

The checkpoint folder retains the 77 members of the earlier delivery, including its original README and logs. The original checkpoint checksum list is relative to that folder. The top-level SHA256SUMS and ARCHIVE-DELIVERY.tsv describe the original delivery, not this current navigation page or the split-file layout. To reconstruct the original delivery for checksum verification, substitute the [original top-level README](https://github.com/shalunov/math/blob/ff5936da6e02d25ce06e9f89174754f2c4eabe5f/invariants-and-universality/lean/preserved-codex/225-whole-unordered-powers/README.md) and concatenate each split table in the order listed in ARCHIVE-DELIVERY.tsv. Public provider paths in the table remain pinned to the original revision. No compiler binaries or object files are included.
