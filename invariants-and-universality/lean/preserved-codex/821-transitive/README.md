# Local selection in transitive membership models (§8.2.1)

This package records a supplementary proof component. The [numbered-result proof index](../../Recent-coverage.md) links the complete theorem and its verification.

[Printed lemma and proof](https://github.com/shalunov/math/blob/f69dd683a549d4c7f792e6fa788f99b132173f5b/invariants-and-universality/Source/InvariantChoice.tex#L146-L180) · [Exact terminal source](src/L821Final.lean#L36-L46) · [Separate measure theorem](src/L821Measure.lean#L31-L55)

`IU821Internal.printed_local_selection_821` proves both local-selection assertions for each supplied transitive set model `M : ZFSet.{0}` with `ZFModel M` and internal `AD M`, for every internally coded typed total relation on its reals. Both evaluations are Borel; the selector graphs and open sequences are internal. The conull domain is certified by one internal open sequence with the stated stagewise Haar bounds, and the comeager domain by one internal sequence of dense opens. `L821Measure` proves just the first assertion without loading the category construction.

This does not assert existence of a model, external sequence closure, or an interpretation for arbitrary first-order models. The existing ordinary [Borel-game component](../../verified/components/IUPrintedLocalSelectionBorelGames821.lean) remains unchanged.

## Original verification

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [source order](source-order.tsv) selects the original 29 public providers at `cb380e9fd60313669c433ede38aff9c9ff392317`, the unchanged 20 earlier proof modules, and 28 continuation proof modules. The two independent axiom-audit modules follow their respective proof groups; neither is a proof dependency. No source or object substitutions were made.

The original [source-bound receipt](receipt.tsv), [validation](logs/validation.txt) and [expanded statement](logs/L821Final.telescope.log) record separate strict compiler and named kernel acceptance for the 28 continuation sources and their audit. Earlier checked sources, logs and [original receipt](original-receipt.tsv) are retained without rerunning them. Both axiom audits together cover 670 names and report only `propext`, `Classical.choice`, and `Quot.sound`. The received source archive (SHA-256 `13810d901da8f01a6cd2e07ec899c3cd6654a631399e235dd8aeb7f7bee8f5dc`) passed all 164 member checksums. Binary objects, private path manifests, and the archive itself are not published.
