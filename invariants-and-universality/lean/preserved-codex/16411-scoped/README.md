# Corollary 16.4.11 · Beyond metrizable hosts

[Printed result and proof, lines 3786–3791](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3786-L3791)

The source is [BeyondMetrizableHostsExact.lean](BeyondMetrizableHostsExact.lean). Its combined theorem is `InvariantsUniversality.OmittedGroup.Metric.beyond_metrizable_hosts`. The simultaneous obstruction is proved outright. The independence assertion is a **conditional reduction** to the preceding corollary's model inputs.

## What the proof establishes

* Lines 31–124 define the SIN neighborhood condition and continuous homomorphisms to arbitrary metrizable groups. For every basic open set contained in some complement of a kernel, select one such homomorphism. The selected maps still detect every nonidentity point. A small dense set gives a small dense image. Countably many radii then give a basis of size at most K in the image and its cardinality is at most K^ℵ₀ = K.
* Lines 133–235 construct a countably based coarser group topology for any given identity neighborhood of a SIN group. Its Hausdorff quotient is metrizable SIN. Pullbacks of these neighborhoods recover the original topology. This proves residual metrizability in the Hausdorff case and provides the coordinates for the positive case.
* Lines 245–294 build the original `SeparatedBySmallGroups` from the selected image groups. The published [simultaneous theorem](https://github.com/shalunov/math/blob/c8d7e682408dd48e43a24a49ef3981f61e7d7392/invariants-and-universality/lean/verified/followup/OmittedGroupSimultaneousExact.lean) at p = 2 supplies one group and one central involution. The discrete topology is put on that same group. Its `GroupShape` includes size (cf K)⁺, local finiteness, class at most two, exponent dividing four and derived group of order at most two. Every abstract homomorphism to any host kills the involution. No bound is placed on the host cardinalities.
* Lines 302–522 prove that the K-fold power of a metrizable SIN universal group of uncountable weight K has weight exactly K, is SIN, and is nonmetrizable. One coordinate per basic identity neighborhood suffices to embed each Hausdorff SIN guest of weight at most K. The proof verifies the induced topology, as well as injectivity.
* Lines 529–624 prove the arithmetic at K = ℵ_(ω₁), including cf K = ℵ₁ and (cf K)⁺ = ℵ₂ < K, and combine the results.

## Model inputs and remaining gap

The [preceding corollary, lines 3779–3784](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3779-L3784) supplies the following mathematical interfaces. Neither is installed as an axiom.

* In an ambient universe with continuum = ℵ_(ω₁), Lean proves the common ℵ₂ guest obstruction and derives the failure of `HasUniversalSIN` at ℵ_(ω₁). Singularity and cofinality are proved internally.
* For the GCH universe the explicit input is `GCH → HasUniversalMetrizableSIN (ℵ_ (ω_ 1))`. The smaller class requires metrizability for both the host and guests. The proof constructs the host for the whole class and also proves that a nonmetrizable host exists. No universal host for the whole SIN class is assumed.

The [pinned index](https://github.com/shalunov/math/blob/c8d7e682408dd48e43a24a49ef3981f61e7d7392/invariants-and-universality/lean/Recent-coverage.md#L176-L182) stops this sequence at §16.4.9. I found no published §16.4.10 declaration to import at that revision. The input above is the printed metrizable positive case expressed with the existing weight predicates and group embeddings. The GCH metrizable construction, existence of the ground model, and the consistency transfer through Add(ω,K) remain external. These are implications in the ambient universe. There is no formal derivation here of a relative consistency statement from Con(ZFC), and the two hypotheses are never assumed together.



**Numbered coverage:** The actual simultaneous central involution is unconditionally checked. The positive SIN conclusion still needs the §16.4.10 GCH metrizable SIN universal-host producer, and the relative-consistency statement needs its actual forcing transfer.

## Original verification

[Exact public source selector](public-selectors.tsv) identifies the 86 unchanged public dependencies by their original paths and Git blobs. Their files are not duplicated here. The [source-bound original kernel receipts](receipts/kernel.log) record the checked scope under stock pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The results use only the standard Lean axiom trio; this does not discharge any stated mathematical hypotheses. 