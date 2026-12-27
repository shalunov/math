# §16.3.6 — Unrestricted binary tensors on the successive product

**Scoped proof. The full numbered result remains open.** The entry point is [IU.Model1636.Integral.successive_integral](src/IU1636Integral.lean#L53). Its only input is the existing GroundGCH. It retains every field of Mixed.Calculation from the original Mixed.successive_mixed and adds Short and Realized on that very product and W-name. See [the printed theorem and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3389-L3410).

## New theorem

Write A for PosetRO (Pair F e) and P for IU1645.tensors A (Fin 2) lam lam. The universe, guest bound and host bound are unchanged. The host has two independent input copies and a separate output. No exponent or family bound is imposed.

* [every](src/IntegralUniversal1636.lean#L36) embeds every T with T.Laws p on p itself, for every Boolean p. Its host is independent of T and p. The actual IU1645.TensorName.embeds fields quantify over all smaller q, including mixed names typed only on q.
* [minimum](src/IntegralUniversal1636.lean#L49) proves P.Exact 1. [short](src/IU1636Integral.lean#L20) applies Mixed.Absorbs.tail_of_short to the singleton cover. For every condition and every original binary tower all sufficiently late stages are universal there. The endpoint also selects a concrete such tower.
* [Realized](src/IU1636Integral.lean#L28) ties the decoder, named real roster and factorization of the new host and tower to the original W. The two input maps into the named real operation in Hosts.Factor may depend on the operation. No Borel property of those maps or of the host's structure is inferred.

## Proof

1. [LocalSections](src/LocalSections1636.lean) makes the global sections of a globally typed named abelian group into an additive group. Restriction is a projection. The span of a family with Boolean domains is measured by the join of events admitting active finite words.
2. [IntegralBounded](src/IntegralBounded1636.lean) and [IntegralKernel](src/IntegralKernel1636.lean) give a locally pure family generating the n-torsion. The maximality argument uses a bounded quotient at an ultrafilter, a finite list of order tests and a Bézout argument. [IntegralFree](src/IntegralFree1636.lean) gives local denominators. [IntegralPivot](src/IntegralPivot1636.lean) minimizes a positive leading coefficient, then its ordinal lift, on all smaller pieces. Triangular induction proves independence and spanning of the multiplication image.
3. [IntegralStages](src/IntegralStages1636.lean) combines the lifted basis and torsion kernel for each factorial. Locally one threshold suffices, with dense representations at every later stage. The common coordinate group is the integer finite words modulo the individual cyclic relations. An unchanging key separates coordinates even if their moving labels coincide. [IntegralEntry](src/IntegralEntry1636.lean) proves localized representation, addition and reflection.
4. [IntegralStream](src/IntegralStream1636.lean) embeds each named group into a sequence group modulo Boolean eventual equality. The output uses a second reduced sequence construction with its own eventual quantifier. The diagonal on the first reduced group is faithful. Separate input and output sorts permit this choice without a retraction. Both local enumerations come from the original Streams via [IntegralRoster](src/IntegralRoster1636.lean).
5. [IntegralBilinear](src/IntegralBilinear1636.lean) clips each decoded entry off the intersection of the two annihilation events and extends the result bilinearly. [IntegralDecoder](src/IntegralDecoder1636.lean) assigns all stages together by the actual named square. [IntegralFit](src/IntegralFit1636.lean) proves agreement on the active generators, on their finite words and then on every pair of guest sections. [IntegralTensor](src/IntegralTensor1636.lean) proves the original tensor laws. Public padding and Mixed.through_tensor handle arbitrary local guests.

## Printed clauses and remaining gate

| Printed clause | Checked scope |
| --- | --- |
| ν, Λ, θ and regularity | Original ℵ₁, ℵ₂, ℵ₃, protection and preservation retained. The ground continuum is ν. |
| Extension continuum and both powers | The same ModelData contains NamedContinuum A lam, FinalPower A nu theta and FinalPower A lam theta. |
| Square, countable power, guessing and bit tests | Same named Streams, decoder, ladder truth, W and Fσ test. The new host uses the same square through Hosts.Tables. |
| Positive varieties | Retains the published named scopes. Adds a single unrestricted binary integral tensor. The five ordinary variety statements in Varieties still require the external interpretation. |
| Standard Borel hosts and cycles | Named operation factorization is checked. The full BorelHosts quantifiers, including the fixed-output, alternating, group and countable cycle assertions, remain external. |
| Negative varieties | Retains the earlier named bounds. The exact ℵ₃ minimum for the printed ordinary arbitrary ambient reduct classes remains external. |
| Relative consistency | Requires a metatheoretic extension with its own interpretation of ordinary sets and quantifiers. No full consistency assertion is made. |

The first external gate is the interpretation of the product's ordinary reals, subsets and quantifiers in an actual extension model. Steps.ordinary_hosts has input Steps.ModelData Prop L W with W of type EastonBV.Name Prop. The retained ModelData lives in A. The ordinary result in the object universe must have that universe's cardinals and full function spaces. Steps.ground_mismatch already excludes the ordinary Coexistence conclusion in the specified ground.

Three attempted specializations have precise obstructions.

* [product_collision](src/IntegralTransport1636.lean#L58) shows that every map of real names to ground Cantor space identifies two entries of the actual roster whose Boolean coincidence is bottom. Even preserving only forced inequality would require injecting ℵ₂ into the ground continuum ℵ₁.
* [nonstandard](src/IntegralTransport1636.lean#L32) gives every ultrafilter a partition name for a natural number agreeing with no checked natural in the quotient. Thus even an ultrafilter-dependent truth-preserving readout into the ordinary naturals fails.
* [missed_open](src/IntegralGeneric1636.lean#L13) constructs, for every directed collection of actual conditions in the ground, a dense open set of that same ground missed by the collection. Meeting a selected list of dense sets cannot justify full ground quantification.

These obstructions apply to same-ground readings. They are compatible with the usual relative-consistency argument in a larger metatheory. A proof in an interpreted extension must establish the ZFC soundness and extension interpretation for the original construction and the ordinary receiver there. None of the obstructions provide this transfer.

## Verification and provenance

The original print at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9 has Git blob 3405598aa5649ec089a6998847d2ebdaf4b58f4c and SHA-256 3118fea61b1a720120e929f19cc34d9c648efa93a2412ccbaee0079eb77fda4f. Lean 4.35.0 is pinned to eb6cafb7290e8bd5f2937522d8d804f58f02bafc and Mathlib to 56a005855ea17e0b0958f73ec801ae140b0a1679.

[imports.tsv](imports.tsv) gives the ordered public provider modules in shalunov/math, with repository paths, revision selectors, Git blobs, exact source and checked object SHA-256 bindings and the original implicit-parameter flag. No unpublished imports are needed. The public selectors are

| Revision | Modules |
| --- | ---: |
| 8d34d2becf0b68072f8eb133f99b943511be3470 | 602 |
| 96bf4fb66e475191591f1e49dc3e75e42d60847f | 38 |
| 4d3418afcdedde0bde5ea40c396ef0a2caff0896 | 20 |
| 265dd0c9f76c02ae0d8b48407390cf02c7fb5376 | 15 |

The final 15 are [the published mixed towers](https://github.com/shalunov/math/tree/265dd0c9f76c02ae0d8b48407390cf02c7fb5376/invariants-and-universality/lean/preserved-codex/1636-successive-mixed-towers). The previous 660 source and object bindings are retained in their original order. The existing providers were reused without recompilation.

[sources.tsv](sources.tsv) orders the 28 new proof modules and final audit. [direct-imports.tsv](direct-imports.tsv) records each import. Original raw logs are in receipts, including the empty strict logs on silent success, the separate leanchecker -v receipts and the [full audit](receipts/AuditIntegral1636.log) of 552 declarations. The only axioms allowed were propext, Classical.choice and Quot.sound. The two shell scripts record the original commands and original workspace locations.

Run python3 verify.py in the extracted archive to check its hashes and receipts. The optional --objects DIR checks the provider object tree. Repeat --checkout REVISION=PATH for public source checkouts. To elaborate and kernel-check just the new files in a fresh directory, add --replay --objects DIR --stock-path PATH with the pinned Lean tools on PATH and a stock-only LEAN_PATH as the --stock-path argument. The archive contains source and receipts, with no compiled objects.
