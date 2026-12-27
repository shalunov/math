# §11.12.2 • Boolean membership events on one countable support

This checkpoint proves the countable support step for one ground name below one condition. The reference is Lemma 11.12.2, “Preservation of agreement”, label `geo:l:random`, in [Geometry-of-Measure-Extensions.tex, lines 1372–1380](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L1372-L1380). The manuscript blob is `da972ca469bce352e9ab5ee6363e88fdb1e833f6`.

## Scope and entry points

All new declarations use namespace `IU11122`. The objects belong to an arbitrary `IU16410.ZFCModel.{0}` called V. Its internal natural numbers index all the maps. Nothing requires external well-foundedness, transitivity or standard omega.

* `IU11122CutBank.lean` lines 167–228 define `Bank` and prove `read_bank`. The inputs are the given fair product, a presentation of its random order, a positive p, a name τ and a ground map from omega to any ground set Q. A single ground event map f works simultaneously for all internal indices and all compatible generics containing p.
* Lines 229–249 prove `positive_ratio_reader`. It constructs an internal surjection onto exactly the codes for positive ratios, allowing equivalent fractions. Every code has a fixed index valid for all generics below p. For an internal cut, `RatioCodes.hits` covers every member.
* Lines 250–262 prove `realized_reader`. It obtains a presentation from `Extension.random_code` on that product. External countability enters only the extra conclusion exhibiting a compatible generic and countable extension.
* The statement identifies the actual extension, old map, filter, bits, sample space, sigma algebra, probability and literal valuation of τ. It states both the filter test and its equivalent in the extension for each event, and the exact readback of the union. The product, presentation, p, name, factor and support stay fixed throughout.

## Proof dependencies

1. `IU11122Rich.lean` defines a ground predicate for event density. It proves closure under binary and increasing unions by splitting events, restricting internal sequences and using continuity of probability. A representative is literally contained in p. It dominates the forcing family and is least modulo null sets. Its mass is zero exactly for an empty family. Generic correctness uses the decision property for a ground set.
2. `IU11122CutNames.lean` constructs the code set inside omega squared and obtains a ground surjection using internal choice. Definable separation builds the conditions refining p which force membership via a checked name. Checked labels have the same valuation. Interpretation on the actual edges, satisfaction, directedness and monotonicity establish the equivalence below p.
3. `IU11122EssentialJoin.lean` takes the internal family of events inside p where the conditions are dense. This family contains the empty event and is closed under binary unions. Ground choice selects one event above each attainable rational threshold. The internal union is still in the family by applying continuity to increasing finite prefixes. It has maximum mass by cut inclusion. Finite additivity and cancellation on all internal positive meshes show that adjoining any other member only adds a null difference. Intersecting each forcing condition with p proves domination. This construction never takes the pointwise union of an arbitrary family of conditions.
4. `IU11122CutBank.lean` lines 13–92 form an internal choice relation and select all events together. The union truth theorem applies to arbitrary internal sequences. Lines 93–161 project a countable bit support onto a list of rows padded by any fixed index if available, handle an empty row set, and prove equality of projections for arrays agreeing on the support. The endpoint uses `ProductSpace.sequence_readout` on this very map. This gives an actual measurable projection, the factor events, their exact preimages, the union on each side and equality of all answers on arrays agreeing on the support.

## Boundary

The equivalences concern membership of checked positive-ratio codes in the valuation of the supplied name. They do not imply that an arbitrary name codes a real. Applying them to another representation of real values requires a verified encoding and a proof that its lower-cut tests coincide with these membership tests. No finite simple-function approximation, ambient Borel evaluator, transfer to another model or proof of preservation is claimed.

## Source and verification

The public provider manifest is [SOURCE-DELIVERY.tsv](https://github.com/shalunov/math/blob/f2149fde8fb17c52854a8a7169f143dd91a0eb07/invariants-and-universality/lean/preserved-codex/11121-internal-fair-product/SOURCE-DELIVERY.tsv), Git blob `1e4c776825a3b6c26ed14092416ab29a19daca1b`. The source paths in it are relative to shalunov/math at that commit. Every one of the 167 modules was rebuilt in manifest order with Lean trust zero. The Git blobs, SHA-256 source digests and all original object digests match. The endpoint imports 161 of these modules transitively, ending at `IU11121CutClosure`. The six later modules were also built and are unnecessary for this import path.

Lean is stock 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib is `56a005855ea17e0b0958f73ec801ae140b0a1679`, verified by the Git tree digest of the local sources. The Lean path contains only rebuilt modules, Mathlib and its packages. All new sources use UTF-8 with LF and a final LF.

* `receipt/providers.tsv` records the full rebuild. `receipt/order.txt` gives the exact import closure in provider order followed by the four new modules. `receipt/new.tsv` lists their source and object hashes, byte counts and direct imports.
* `receipt/*-strict.receipt` record each exact build command and the corresponding source and object hashes. `receipt/*-kernel.receipt` record separate named stock kernel checks. `receipt/IU11122CutBank-fresh.receipt` covers the endpoint with its imports in a fresh kernel environment.
* `receipt/heads.receipt` records definitions and theorem heads. `receipt/audit.receipt` and `receipt/exports.tsv` cover all 48 named exports, including 38 theorems. The only axioms reported are propext, Classical.choice and Quot.sound.
* `receipt/manifest.tsv` indexes the retained files. The provider manifest and provider receipts identify public imports by hash. This is a local checkpoint. No transfer or publication is implied.
