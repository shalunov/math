# Three levels in one signed–Cohen extension

[Corollary 16.3.9, uni:mb:three-levels](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3500-L3559)

The entrypoint [IU1639.NamedGroup.Successive.three_levels](src/SignedThreeLevels1639.lean#L74) assumes only ground GCH at universe 0. It gives the locked preparation, an actual signed witness g, the bounded stages and the calculation in one complete Boolean algebra. That algebra is the regular-open completion of g.Full × Add(ω, κ⁺), where κ = ℵ₂ and θ = ℵ₄. The Cohen conditions are finite. The proof works directly in the product. It uses the positive signed witness from [signed_preparation](upstream/NamedEntry1639.lean#L18), which uses [locked](upstream/StageGraphs1639.lean). The specialized §16.3.6 endpoint is absent from the import graph.

This is a Boolean-valued relative consistency theorem with the project's W-name semantics. The ground GCH assumption and the final power-set statements refer to different algebras. The theorem makes no assertion of a transitive model in Lean or of an arithmetized consistency proof for ZFC.

## Statement and interpretation

[Calculation](src/SignedThreeLevels1639.lean) gives a nontrivial completion, preservation of infinite cardinals and ordinal cofinalities, and the exact named sizes of the three power sets. The continuum is ℵ₃, with κ below it. Both 2^ℵ₁ and 2^κ are ℵ₄. It also includes the ladder, a binary table minimum, explicit hosts for named guests and both group minima.

For a name V for a set of equation codes let A be the truth value that some V-group is nonabelian and F the truth value that the class-two law fails. For **every** V and t, [ThreeTruth](upstream/ThreeTruth1639.lean) computes the Boolean value of [WleastGroups](upstream/GroupMinima1639.lean).

| Minimum | Exact Boolean value |
| --- | --- |
| 1 | complement of A |
| ℵ₃ | A ∧ complement of F |
| ℵ₄ | F |

The parameter t = true requires every host to model V. The parameter t = false permits arbitrary groups. [Prices and Attained](upstream/ThreeMinima1639.lean) also give the actual minima on every positive condition, both for indexed families and for sets of W-names. They provide a witnessing set of hosts. The name quantifier includes new laws and new multiplication tables. [read_laws, read_table and covers_names](upstream/GraphTruth1639.lean) identify the coefficient and name formulations. The prior [ordinary reading](upstream/Comparisons1639.lean) remains available, unchanged.

## Main proof steps

1. [SignedBase](src/SignedBase1639.lean) constructs the intermediate square at θ = ℵ₄. [OpenPull](src/OpenPull1639.lean), [Freeze](src/Freeze1639.lean) and [ProductSquare](src/ProductSquare1639.lean) give the complete embeddings, local readings and bounded-stage decoders. [SignedCuts](src/SignedCuts1639.lean) captures every κ-array at all sufficiently late stages.
2. The stage algebra can have size ℵ₄. [SmallCenter](src/SmallCenter1639.lean) and [ThinBasis](src/ThinBasis1639.lean) separate the bound on the set of sections from the κ-sized list of representatives needed locally. [NamedForms](src/NamedForms1639.lean), [LocalMatrices](src/LocalMatrices1639.lean) and [PieceLifts](src/PieceLifts1639.lean) realize the commutator entries and corrected powers on their supports. [SignedReceiver](src/SignedReceiver1639.lean) applies the prior limit construction to obtain equality-preserving and equality-reflecting maps. [SignedHost](src/SignedHost1639.lean) compresses these maps and mixes the exponent decisions.
3. [ListOfHosts](src/SignedUpper1639.lean) records ℵ₃ bounded-stage hosts, each satisfying the given laws at the top condition. Every class-two guest is accepted eventually. [NamedHosts](src/SignedThreeLevels1639.lean) gives the form with arbitrary W-names for carriers, operations and embedding graphs.
4. [ProductBinary](src/ProductBinary1639.lean), [StageBits](src/StageBits1639.lean) and [BinaryTruth](src/BinaryTruth1639.lean) prove the binary minimum directly, including all W-family budgets. [ProductMinima](src/ProductMinima1639.lean) applies the graph obstruction to a noncommuting pair on a positive piece, even for arbitrary hosts.
5. [ProductProtection](src/ProductProtection1639.lean) and [ProductLadders](src/ProductLadders1639.lean) preserve cardinals, cofinalities and ladder guessing. [NamedReflection](src/NamedReflection1639.lean) through [BothPatterns](src/BothPatterns1639.lean) compare mixed branches on their overlap. Both commutator patterns are treated. The resulting lower bound is θ. The upper bound counts all tables.
6. [ProductTruth](src/ProductTruth1639.lean) combines these bounds with the existing abelian result. [ProductPowers](src/ProductPowers1639.lean) and [ProductReals](src/ProductReals1639.lean) give exact internal power-set sizes by local enumeration and separated names.

## Checks and source order

Lean 4.35.0 uses Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The [toolchain record](receipts/toolchain.txt) includes the Lean compiler commit, binary hashes and Mathlib manifest digest. The exact Mathlib dependency manifest is included.

* [Delta](delta.tsv) contains 36 production modules (3,299 lines) and one audit (351 lines). Each has a strict trust-zero compilation and separate named kernel replay in [receipts](receipts/checks.tsv). The [audit](receipts/AuditSigned1639.log) prints the entrypoint and definitions, checks 56 dependency paths and reports axioms for 277 names. The only axioms are propext, Classical.choice and Quot.sound.
* [Entry](Entry.lean) separately imports the production endpoint and checks that the two group conclusions and preservation can be projected at the printed parameters. See [its own compiler and replay receipt](receipts/Entry.log). [ProbeImports](ProbeImports.lean) reads the production environment's actual [4,149 imports](receipts/imports.tsv). Both are test clients outside the 37-file delta.
* [Sources](sources.tsv) gives all 525 project modules in dependency order, with local paths, direct imports, Git blobs, SHA-256 and object hashes. [Pins](pins.tsv) maps the 488 included upstream sources to [one public revision](https://github.com/shalunov/math/tree/1c0e64a049f92c85189bf3eb685820ef40514e41/invariants-and-universality/lean). The package includes 453 previously checked production sources and 35 additional public imports. The old named and middle audits are outside the production graph. Historical manifests and receipts in manifests/ refer to their original package layouts. Their original paths and digests are retained for provenance. The current package uses upstream/ for the corresponding sources.
* Run `python3 check.py` to authenticate sources, receipts and dependency records offline. In the pinned Lean/Mathlib environment, `python3 check.py --warm /path/to/upstream/objects --objects-only` checks the prebuilt imports including sidecars. Multiple roots are accepted. Omitting `--objects-only` builds and replays just the 37 new files in a fresh directory, then checks the import graph. The package contains source only. It assumes the pinned Lean and Mathlib environment for builds.
