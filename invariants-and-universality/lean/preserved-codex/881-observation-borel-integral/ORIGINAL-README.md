# §8.8.1 · Integration over the observation Borel sets

The endpoint is `IU881.Freeze.observation_borel_integral_readback` in
`src/IU881BorelReadback.lean`. In every `IU823FO.Model` with `AD M` and
the original `obstructs p G B`, it gives the unique native fair graph μ
and proves `borelReadback` for each internal input word a. In particular,
for every internal Borel observation event E it gives

    ∫_{obs⁻¹(E)} Q(obs(x)) dμ(x) = μ(inputCell(a) ∩ obs⁻¹(E)).

Here obs is the original least-live observation and Q is the original
`limitPrice M G B μ a`. The proof identifies the two graphs themselves on
`ActualBorel M`. Both satisfy `FiniteCutLaw`, with total μ(inputCell(a)).
All indices range over the model's own naturals. The scope ends at this
measure identity. The obstruction remains a hypothesis and the full
numbered theorem remains open here.

## Proof guide

1. `IU881ObsPull` proves the literal cylinder pullback and constructs
   the internal class of Borel codes with Borel pullback. It uses
   `openSigma_of_cylinders` for opens and proves stability under complements
   and coded countable unions. `IU881MarkedLaw` restricts μ and pulls back
   disjoint rosters to obtain the graph `aMeasure`.
2. `IU881DyadicCuts`, `IU881PriceBins` and `IU881FiniteBins` construct the
   mesh, Borel cells for Q composed with obs, and finite graphs on the
   initial segment of length 2^m. Each tape has a unique bin with grid
   value at most its price and error at most 2^(-m). Positive grid
   boundaries belong to the preceding bin.
3. `IU881CutSums`, `IU881DyadicSum` and `IU881LowerIntegral` sum the
   products of grid values with cell masses and take the union of these
   lower cuts over all levels. Comparison across levels gives a uniform
   one-mesh estimate. Finite additivity and domination by μ give
   disjoint-roster additivity via the tail bound in `IU881MeasureTail`.
4. `IU881StopTests`, `IU881LateGood` and `IU881BadTail` use the stopped
   partitions for Borel tests on the actual delayed prices. On each
   observation cell, the increasing late-good sets exhaust its intersection
   with the common conull set. Continuity from below controls the discarded
   mass. `IU881PriceError` sums the two inequalities on stopping cells,
   bounding the error by the mesh plus discarded mass. In
   `delayed_convergence` each contribution is bounded by half the desired
   mesh. This proves equality with the unchanged stopped mass.
5. `IU881BorelReadback` specializes this argument to all observation
   cylinders. `integral_total` uses the length-zero cylinder for equality
   of totals. `IU881FiniteLaw` proves uniqueness for finite laws by
   cancellation on partitions, the internal cylinder-intersection
   agreement class, and `sigma_preserves`. The proof uses no normalization.

## Source and verification records

The only direct import from the previous proof is `IU881ObservationReadback`,
Git blob `bf20c2394b4cffa3004d1ed9bd5d3f9fc8c1e435` at shalunov/math
`850df2f6e442d987afc5313268ee7e6b58896255`. The finite-law argument
uses the cylinder machinery of `IU862LawCode`, Git blob
`1ce4e0d39d7dbe6d01bc5d9886069eb97f7fa9b1`.
`Providers.tsv` records 369 frozen proof imports from shalunov/math with
their revisions, paths, import edges, Git blobs, source hashes and object
hashes. `Platform.tsv` pins 925 modules including Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679` and its packages. Frozen sources
and objects were hash-checked before and after the new checks.

`Modules.txt` and `run/source-order.tsv` give the order of the 15 new
proof modules and the audit module. `run/inputs.sha256` binds the checking
scripts, dependency manifests and lists of modules and declarations.
Each strict and kernel receipt records the input digest, preceding
source-order digest, and source and object hashes. Lean 4.35.0 ran with
trust zero, warnings as errors and auto-implicit parameters disabled.
Stock leanchecker replayed each named new module separately. The
`IU881BorelAudit.strict` receipt includes expanded definitions, named
types and axiom checks. `run/receipts/named-axioms.txt` contains the
170 named axiom results, including 139 theorems. The final theorem uses
only propext, Classical.choice and Quot.sound.

Run these checks from the extracted archive root to inspect the records
without running Lean.

    sha256sum -c SHA256SUMS
    python3 verify-receipts.py
    python3 verify-chain.py

The original `check.sh` is included for provenance. It expects a fresh
directory without a run tree, the same compiler and pinned provider
objects, IU881_SOURCES as a JSON mapping from provider group to flat
source directory, IU881_MATH as the Mathlib root, and IU881_IMPORTS as
the colon-separated absolute object search path. The archive contains
the new sources, manifests and receipts only. Compiled objects and
upstream source copies are omitted.
