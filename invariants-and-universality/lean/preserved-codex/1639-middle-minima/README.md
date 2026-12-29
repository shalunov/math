# §16.3.9 · All three minima in the Cohen completion

**The relative-consistency assertion is still open.** The named group calculation is proved over the intermediate hypotheses below. The missing step is the interpretation of the signed forcing in that intermediate universe.

[Printed statement and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3500-L3559) · [Lean entrypoint](src/ThreeLevelsAdd1639.lean#L49) · [Exact binder and axiom output](receipts/AuditMiddle1639.log) · [Proof dependencies](receipts/reachability.txt) · [Source order](sources.tsv)

## What is proved

`IU1639.NamedGroup.Middle.named_three_levels` starts in a universe with CH, 2^ℵ₁ = 2^ℵ₂ = ℵ₄, a universal induced graph on ℵ₂ and an interval ladder system. It takes no group cover, decoder, section map, or final price as input.

It gives [StageStatement and NamedStatement](src/ThreeLevelsAdd1639.lean#L17). The final Boolean algebra throughout the named statement is `IU1638.AddRO (ℵ_ 3)`, the regular open completion for adding ℵ₃ Cohen reals. The conclusions on this algebra include preservation of infinite cardinals, continuum ℵ₃, the two powers ℵ₄, preservation of guessing for arbitrary club names and the exact binary square minimum ℵ₃. The κ = ℵ₂ of the universality calculation is strictly below this continuum.

For **every** equation name V and each t in Bool, write N for the Boolean value that a nonabelian guest exists and F for the value that the class-two identity fails. The [three equalities](src/ThreeTruth1639.lean#L31) are as follows.

| Budget | Boolean value of `WleastGroups t κ V` at the budget |
| --- | --- |
| 1 | Nᶜ |
| ℵ₃ | N ⊓ Fᶜ |
| ℵ₄ | F |

For t = true, the hosts satisfy the variety. For t = false, the hosts may be arbitrary groups. [The named minimum](/invariants-and-universality/lean/preserved-codex/1639-named/src/GroupMinima1639.lean#L15) includes survival of the indicated cardinal, a family of the required size, and exclusion of every shorter ordinal name. [Prices](src/ThreeMinima1639.lean) also proves attainment on each nonzero condition p. If p meets F the minimum for that whole condition is ℵ₄. If p avoids F and meets N it is ℵ₃. If p avoids N it is 1. These results include a witness set of W-names, the least cardinal for the set test, the least cardinal for the indexed test, and the equality with the indexed infimum.

## The new middle upper bound

* [UniformLocal1639](src/UniformLocal1639.lean) stabilizes the two exponents m and n for the actual identity name. The proofs use n ∣ m and n ∣ binomial(m,2), including zero exponents. Each stage uses the count of section names and the Boolean algebra size supplied by the unchanged exact transfer. The host is chosen before the arbitrary guest.
* [Canvas1639](src/Canvas1639.lean) uses the earlier abelian embedding to put the centre and the quotient by local centrality in a fixed section group. [ModCenter1639](src/ModCenter1639.lean) tests the latter equality by all commutators. [CutPoints1639](src/CutPoints1639.lean) restricts a section to a condition and gives it value 1 elsewhere.
* [BoundedCoordinates1639](src/BoundedCoordinates1639.lean) proves local cyclic decomposition for bounded torsion by purity and maximal stable order. [Coordinates1639](src/Coordinates1639.lean) adds the torsion-free coordinates at each factorial level. Primitive leading coefficients on overlapping supports are reduced by integer division. The process descends in the ordinal index.
* [Lifts1639](src/Lifts1639.lean) chooses lifts whose required powers are central on the entire section. [HandleForms1639](src/HandleForms1639.lean) builds one form on two cyclic sums. [Colors1639](src/Colors1639.lean) realizes the triangular commutator table, and [MatchLifts1639](src/MatchLifts1639.lean) chooses central roots so the prescribed powers and commutators are simultaneous. The [torsion slice](src/Receiver1639.lean) has size at most κ and satisfies both exponents. Its [Boolean equality](src/PairValue1639.lean) uses discrete axes and section equality in the centre.
* [Traces1639](src/Traces1639.lean) collects words in the two groups simultaneously. A word of local quotient value zero lies in the graph of the central map. [Selections1639](src/Selections1639.lean) chooses images at each level. [LimitMap1639](src/LimitMap1639.lean) takes sequences with local eventual equality. Every projection enters a factorial level on a refinement, and products with finitely many entries therefore stabilize locally. The sequence space has size at most κ by κ^ℵ₀ = κ. [Reflect1639](src/Reflect1639.lean) tests all commutators to place a local kernel element in the centre, where the map is faithful. [SectionMaps1639](src/SectionMaps1639.lean) converts preservation and reflection on all refinements to a genuine Boolean embedding graph.
* [NewStageList1639](src/NewStageList1639.lean) exhibits ℵ₃ entries, each the push of an actual receiver from a bounded stage at least as late as the index. Every new class-two multiplication table is accepted at all sufficiently late entries. [UniformLocal1639.minimum](src/UniformLocal1639.lean#L64) applies the original lower obstruction to both host classes. The statement also applies to varieties whose laws first appear at a later stage.

## Remaining interpretation

The unchanged [signed preparation](/invariants-and-universality/lean/preserved-codex/1639-named/src/NamedEntry1639.lean#L18) uses the real `IU1635.uni_locked_block_complete` with (ν, Λ, θ) = (ℵ₁, ℵ₂, ℵ₄). It produces one signed g with `IU1635.Universal g.Full (Order.succ ℵ₁) g.host`, `IU1635.Powers g.Full (ℵ_ 2) (ℵ_ 4) ℵ₁` and `IU1635.Guesses g.Full (ℵ_ 2) ℵ₁ (IU1635.ladderSet (ℵ_ 2) ℵ₁)`. These concern names and Boolean values over g.Full.

For that same g an interpretation must supply the following literal arguments together **inside the intermediate universe** where the Cohen proof runs. These are the binders of `named_three_levels`.

```lean
(ch : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁)
(hp : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ 4)
(hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4)
(G : IU.Root.GraphCode (ℵ_ 2 : Cardinal.{u}))
(hg : ∀ X : IU.Root.GraphCode (ℵ_ 2 : Cardinal.{u}), Nonempty (X.graph ↪g G.graph))
(L : IU.Root.Ch17.JointGroups.IntervalLadderSystem (ℵ_ 2 : Cardinal.{u}) ℵ₁)
```

A flat implication to these statements in the GCH ground universe would contradict its powers. The existing [§16.3.6 construction](https://github.com/shalunov/math/blob/20c85d4946d403a572a096174cfb6f3b859b6839/invariants-and-universality/lean/preserved-codex/1636-receiver/src/IU1636Locked.lean#L48) has [θ fixed to ℵ₃](https://github.com/shalunov/math/blob/20c85d4946d403a572a096174cfb6f3b859b6839/invariants-and-universality/lean/preserved-codex/1636-scoped/src/IU1636Application.lean#L21). Its Boolean output and ordinary receiver have different base types. This delivery imports no §16.3.6 specialization.

The new result ends at the full Boolean statement for the second step. The earlier [ordinary realization](/invariants-and-universality/lean/preserved-codex/1639-named/src/Comparisons1639.lean#L34) remains separately available. A two-valued reading requires the following arguments together in the final universe.

```lean
(hc : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 3)
(hp : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ 4)
(hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4)
(L : IU.Root.Ch17.JointGroups.IntervalLadderSystem (ℵ_ 2 : Cardinal.{u}) ℵ₁)
(hu : ArrayNumber 2 (ℵ_ 2) (ℵ_ 2) Bitslot.{u} = ℵ_ 3)
```

## Files and checks

* [delta.tsv](delta.tsv) lists the 37 new production modules (2,751 lines) plus the 311-line audit, in dependency order with source and object hashes. The namespace is `IU1639.NamedGroup.Middle`.
* The original `base/` directory is reconstructed from [35 pinned public source files](public-retained.tsv); their original identities are in [frozen.tsv](frozen.tsv). Only the 34 production files are reachable. The older audit is preserved outside the build. No base or public module was rebuilt or replayed for this delivery.
* [sources.tsv](sources.tsv) records the exact source order and Git blob for 382 public modules at [20c85d4946d403a572a096174cfb6f3b859b6839](https://github.com/shalunov/math/tree/20c85d4946d403a572a096174cfb6f3b859b6839/invariants-and-universality/lean), 34 frozen dependencies and 38 new modules. [imports.tsv](receipts/imports.tsv) reports all 3,817 modules in the production import closure as read from the running Lean environment, including 3,364 standard library, Mathlib and package modules.
* [checks.tsv](receipts/checks.tsv) records strict compilation and independent `leanchecker --verbose MODULE` replay for each new module. [AuditMiddle1639](src/AuditMiddle1639.lean) checks the endpoint type, prints its definitions, audits 247 declarations, constructors and projections, and verifies 49 paths from the endpoint in the proof terms. [The axiom list](receipts/axioms.json) contains only `propext`, `Classical.choice` and `Quot.sound` across the audited declarations.
* [Additional import hashes](receipts/sidecars.tsv) lists the SHA-256 digests of 708 accompanying Lean module files for the 236 dependencies that use split compiled artifacts.
* [Toolchain](receipts/toolchain.txt) pins Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679, the Mathlib dependency manifest and both executables. [Print identity](receipts/print.txt) records the Git blob and SHA-256 of the immutable TeX.

Run `python3 check.py` for offline receipt and integrity checks. For a clean build of the new modules use the pinned Lean and Mathlib environment with the matching public and frozen objects. The checker authenticates the upstream objects, uses an empty output directory and checks only the new sources.

```sh
python3 check.py --warm /path/to/frozen-objects /path/to/public-objects --jobs 3
```

Multiple public object roots are accepted. Prebuilt modules must have the exact object hashes in the manifest. The source-only package contains no compiled artifacts.

### Public custody of retained sources

All 35 retained source files are already public at the exact Git blobs in `public-retained.tsv`; use the indicated blob to restore its archived `base/` path for an exact replay. The source package here contains the unchanged 38 new Lean sources, strict/kernel receipts and the complete proof source order without duplicating those donors. The named middle upper bound is a scoped, single-Cohen-completion minimum; transfer of the earlier signed forcing and ordinary relative consistency remain open.
