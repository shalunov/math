# Missing face tables in the transitive interpretation of a generic quotient

**Scope** — §17.9.4, a checked continuation of the public generic-fragment theorem. The argument now interprets the internal sets, function graphs, decoder arrays, families and both cardinal calculations in a common transitive set. The club-of-hulls quantification of the published input remains in force. This delivery does not establish a full forcing or ZFC satisfaction theorem and should stay classified as scoped.

## Statement and sources

* [Printed lemma and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L5689-L5720). The transfer and jump assumptions are at lines 3133–3146 and 3720–3725 in that revision.
* [Unchanged generic endpoint](https://github.com/shalunov/math/blob/ab59b0ffc07b0373b087c8bc06dc83f362799599/invariants-and-universality/lean/preserved-codex/1794-generic/src/IUPrintedMissingFaceTables1794.lean#L146). The only direct project import from outside this delta is `IUPrintedMissingFaceTables1794`. The public theorem `IU1794.Extension.missing_face_tables_17_9_4` is applied once and its witnesses are retained.
* [New endpoint](src/IUInternalMissingFaces1794.lean#L76) in namespace `IU1794.Extension.Internal`. The entry module is `IUInternalMissingFaces1794`. The exact audited heads and expanded predicates are in [the audit output](receipts/AuditInternal1794.log).

```lean
theorem internal_missing_face_tables_17_9_4 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      CohenExtension (ℵ_ ω₁ : Cardinal.{u}) (ℵ_ ω)) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanExtension B κ (theta κ.ord.cof)) ∧ CohenExtension κ (theta κ.ord.cof))
```

For club-many ground fragments the specified filters exist when the fragment is countable. Every such filter has the indicated projection to a generic. The Boolean branch assumes the printed partition count. It constructs an interpretation before testing the internal continuum equality. The two Cohen instances retain the projection from Add κ, its literal bit equivalence, preservation of owned uncountable cardinals and the internal continuum calculation. They establish the conclusion without assuming the continuum equality. In the general case θ is the ground supremum of the finite power iterations starting at the cofinality of κ. Under GCH the special case uses κ = ℵ_(ω₁) and θ = ℵ_ω.

## What the proofs supply

1. [InternalPowers1794](src/InternalPowers1794.lean) through [InternalBanks1794](src/InternalBanks1794.lean) construct full powersets and products of names, then the set of total, single-valued graphs by separation. Keys recover graphs and evaluation. The decoder domain is the internal function set on the finite positions with values in the label ordinal. Each array is a function into the resulting decoder set.
2. [InternalTables1794](src/InternalTables1794.lean), [WorldArrays1794](src/WorldArrays1794.lean) and [WorldFamilies1794](src/WorldFamilies1794.lean) normalize graph representatives, transport table coverage both ways and construct the range of the decoder enumeration. [WorldCardinals1794](src/WorldCardinals1794.lean) compares the graph sizes with the public size predicates.
3. [InternalCollapse1794](src/InternalCollapse1794.lean) collapses the well-founded extensional quotient to an actual transitive PSet. Membership is reflected, equality corresponds to PSet.Equiv and the pairs become {{x},{x,y}}. [CollapsedFunctions1794](src/CollapsedFunctions1794.lean) proves function and power membership equivalences for every candidate in this universe. [WorldIndices1794](src/WorldIndices1794.lean) and [RealizedArrays1794](src/RealizedArrays1794.lean) identify axes, tuples, tagged faces, inputs and indices. [CollapsedArrays1794](src/CollapsedArrays1794.lean) and [CollapsedSizes1794](src/CollapsedSizes1794.lean) give the semantics of coverage and cardinal comparison. SetAtMost U a b means a partial single-valued relation on b onto a, witnessed in U.
4. [WorldReindex1794](src/WorldReindex1794.lean) constructs the graph of reindexing internally in both directions. [Domains.realize_ordinal](src/OrdinalGraphs1794.lean#L72) accepts any W in the transitive universe that is a function on the actual ordinal J into the decoder set. It returns one owned L with Reads and Decoder, and identifies the two ordered pairs and the output bits for every row and every label tuple. The ordinal addresses cover all of J. The literal premise W ∈ universeSet w is essential.
5. [OrdinalFamilies1794](src/OrdinalFamilies1794.lean) identifies coverage by an ordinal-indexed list with coverage by a member of the power of the decoder set enumerated internally by that ordinal. [Domains.Exact](src/ExactInternalFaces1794.lean#L47) proves attainment at Q and failure at every J ∈ Q. Each shorter array misses a single table simultaneously for all its rows and all label assignments. The domain of labels is the tagged disjoint union of faces. Each evaluation uses exactly one label for each face. [OrdinalValues1794](src/OrdinalValues1794.lean) identifies members with predecessors and proves the natural-number order has type ω.
6. [Interpretation.Realization](src/InternalModel1794.lean#L59) records transitivity, full powers of ω and K, internal bijections K ≃ P(ω) and Q ≃ P(K), initiality of K and Q, strict |T| < K and all finite arities n ≥ 2 in the same interpretation. The axes come from the public ground construction and retain the bound |Xᵢ| ≤ |T|. The proof of strictness permits collapse of T in the Boolean branch. [Interpretation.continuum_iff](src/InternalModel1794.lean#L44) identifies the ordinary internal bijection with the exact public InternalSize condition.

## First remaining join

For the unrestricted extension reading, one still needs the extension interpretation at the intended ground and generic. On the actual objects here the carrier being identified is `m.U = universeSet m.model.founded` for `m : Interpretation G κ θ`. Its members are precisely the sets equivalent to `collapse m.model.founded x` for `x : World G`. A comparison with an independently specified full extension would have to identify the membership structure and the interpreted parameters with those of that extension, in particular the powers, graph sets and enumerations quantified here. For a proposed carrier V at this same PSet level, the direct carrier comparison would be `PSet.Equiv V m.U`. No such full extension carrier or satisfaction identification follows from the public fragment theorem. A countable hull cannot serve as an unrestricted source of external arrays.

The separate §17.9.5 predicate `IU1795.BankGraphs G κ I` quantifies over arbitrary external maps from a traced ordinal to rules. The new result quantifies over actual graphs W ∈ m.U. There is no implication to that external predicate or to the external trace cardinal equations. This package neither imports nor duplicates the §17.9.5 adapter or the full generic-truth work.

## Verification and reuse

The archive contains only the new source, audit and inventory probes, manifests, scripts and run receipts. The 21 proof modules and one audit module total 2,905 lines. The 57 original Lean inputs are selected by pinned public commit, repository path, Git blob and SHA-256 in [public.tsv](manifests/public.tsv). Their warm object hashes are recorded there too. [closure.tsv](manifests/closure.tsv) lists all 2,674 loaded modules in actual import order, including the audit. Lean sources are relative to the toolchain's src/lean, package sources to the package root, public sources to shalunov/math and delta sources to this archive. [packages.tsv](manifests/packages.tsv) pins Lake revisions. [imports.tsv](manifests/imports.tsv) gives the 114 literal edges from the project sources. [delta.tsv](manifests/delta.tsv) gives byte, line, SHA-256 and Git blob values for each new source.

The clean run used Lean 4.35.0 with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 and the existing checked import objects. All [22 strict builds and 22 named kernel checks](receipts/results.tsv) exited zero. Each module was compiled with trust zero, both implicit modes off and warnings fatal. Separate leanchecker processes replayed each named module from its imports. These are Lean kernel replays, without a fresh replay of protected dependencies or an external kernel implementation. [axioms.tsv](manifests/axioms.tsv) inventories all 247 new explicit declarations, including 134 theorems, plus three public anchors. The only axioms reported are propext, Classical.choice and Quot.sound. The source and object hashes of all 2,652 dependencies were checked before export.

For an offline check, unpack the delivery and run the following from its root. The first command verifies the delivered bytes without dependencies. The remaining commands require Lean 4.35.0 and existing authorized public imports. Set LEAN_PATH to absolute roots for the checked project objects and the Lake packages' build/lib/lean directories. Use the same roots as the original build for --warm, which requires exact object hashes. The Git repository must contain both commits. The scripts never fetch or publish.

```sh
python3 verify.py
python3 verify.py --repo /path/to/math --packages /path/to/.lake/packages --warm
bash check.sh /unused/absolute/output/path
```

To rebuild the prerequisite objects separately from public sources, use the module order in closure.tsv and the exact commit selectors in public.tsv. The included check script compiles only this delta into an empty directory. The inventory probe is outside the proof import chain.

### Public-source handoff

The 57 public donor blobs match live repository paths. The exact independent registered work here interprets tables and arrays in a supplied suitable generic quotient; it is not the complete printed club-of-hulls plus same-extension theorem.

All Lean files retain their original bytes; no new compiler or kernel replay was run for this release.
