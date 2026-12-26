# §4.9.1: free bits in every column

[`InvariantsUniversality.JPCube.printed_free_bits_4_9_1`](src/IU491FreeBits.lean#L15-L34) proves the [printed lemma](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/prime.tex#L22-L64). For any countable partition into infinite columns, a Borel set that is nonmeager or has positive Haar measure contains a cube leaving infinitely many bits free in each column. In both cases, if the set is lightface Δ¹₁ and the partition is recursive, the entire partial assignment is hyperarithmetic, including the mask of free coordinates.

The nine original proof modules use the exact already-public [`JPCube`](../../marked/JPCube.lean) and the unchanged [checked effective separator](src/IU491EffectiveSeparation.lean), which converts the complementary recursive projections to a well-founded computable Borel code. The [source order](public-replay-order.tsv) selects both exact providers once. The original [strict compile and named replay transcript](receipts/commands-redacted.log), [expanded telescope](receipts/Expanded.stdout) and [axiom reports](receipts/Axioms.stdout) verify the two ordinary regimes and both effective regimes. The older separator's original [compiler](receipts/separator-original-compiler-redacted.md), [kernel excerpts](receipts/separator-original-kernel-redacted.md) and [raw axiom output](receipts/separator-axioms.stdout) are separate retained evidence; the new commands verify the same old source and object before and after.

Lean 4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Exact source hashes and original receipts were preserved; no publication-time build. The following original logs or earlier receipt excerpts had machine paths omitted:
- `receipts/commands.log`: unredacted SHA-256 `688c27fcd6a1f2fea9942fcc890c33097caa0105ab1aa87d6e7be49df2a8089c`
- `receipts/Axioms.deps.stdout`: unredacted SHA-256 `1d2e64299389cb7293d3641f412a0fd82c1042851f1ea55bfa547386efbcbb4e`
- `receipts/Imported.deps.stdout`: unredacted SHA-256 `1d2e64299389cb7293d3641f412a0fd82c1042851f1ea55bfa547386efbcbb4e`
- `receipts/Expanded.deps.stdout`: unredacted SHA-256 `1d2e64299389cb7293d3641f412a0fd82c1042851f1ea55bfa547386efbcbb4e`
- `separator-original-compiler excerpts`: unredacted SHA-256 `4826ca5eb021900890d239daabaf90668f44fc7b56edcc9761c46350042e070e`
- `separator-original-kernel excerpts`: unredacted SHA-256 `44fbd9960b971a64d1bad0545da266560d4d59e702926930eedb3eaeb032c0c3`
