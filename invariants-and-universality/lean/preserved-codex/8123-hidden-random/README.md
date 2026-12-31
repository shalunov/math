# A prior random parameter permits recovery of each randomness-preserving output

Theorem 8.12.3, [printed statement and proof](../../../Source/martin-randomized-intersections.tex#L226-L279). The checked source is the actual published statement, pinned to commit `090324d7b9085a9c23fcd40ee4a22ae4e5c66e93`, Git blob `452898cc37737ad80614c481679cdbc386b09e7e` (unchanged at the proof release).

* [`HiddenLC.hiddenRandomIndividual`](HiddenLC/Ordinary.lean): ordinary tapes and fair Haar measure. For each fixed base A, the conull choice of prior random parameter P comes before every r, G and V; B is A joined with P. The two genericity oracles are the jump of B and B joined with r; relative randomness is over A joined with V. Under exactly these hypotheses, if V is computed from B joined with G, it is computed from B.
* [`HiddenLC.Internal.hiddenRandomIndividual_ad_dc`](HiddenLC/Model.lean): the same conclusion in each arbitrary represented model satisfying AD+DC, with the exceptional set thin at every internal precision; `hiddenRandomIndividual` already follows from the book's internal AD interface. The quantification is over the model's own reals, program indices, and natural numbers.
* [Projection](HiddenLC/Projection.lean) and [Separation](HiddenLC/Separation.lean) supply the ordinary closed missed-projection and Borel null exceptional set, and internal separation and thinness arguments. The [typed client](lc/Client.lean) checks both exact printed heads and the actual named density and genericity providers, not additional hypotheses.

## Verification and incremental replay

The source-only package has 16 new modules and 67 new theorems. The original [typed client and 69 named axiom checks](lc/evidence/Client.txt) cover all new theorems and the two retained providers, using only subsets of `propext`, `Classical.choice`, and `Quot.sound`. The original [named kernel replay](lc/evidence/Kernel.txt) covers all 16 modules. See the original [proof correspondence and technical receipt](lc/README.md) for the finite-table search, charged rows, ordinary omission estimate, model-internal switching injection, uniform bounded averaging, null exceptional projection, and recovery contradiction. The archive's original note describes its historical object handoff; this public package is source-only. [Original archive hash](archive-provenance.sha256), [source/receipt hashes](lc/evidence/Source.sha256), and [original new-object fingerprints](lc/evidence/Objects.sha256) are retained; no old dependencies or compiled objects are copied.

The actual imports are the already-published [§8.9.4 package](../894-alternating-products/README.md) and its inherited [A.4.5](../a45-first-jump/README.md), [§8.9.3](../893-least-predecessor/README.md), and [§8.11.4](../8114-ordinary-yu/README.md) providers. The five [prior package source/object-manifest fingerprints](lc/evidence/Public894.sha256) match exactly the public §8.9.4 files at `4388a9a6b6d838e22aac4fea3f09a6f4bc0159d1`. The [416 retained object fingerprints](lc/evidence/Warm.sha256) equal the union of the 257 previous external objects, 48 ordinary §8.9.4 objects, and 111 internal §8.9.4 objects. [Direct imports and module roster](lc/evidence/Modules.tsv), [their object fingerprints](lc/evidence/Imports.sha256), and [source order](lc/SourceOrder.txt) give the exact interfaces and build sequence.

Use Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. With the existing checked provider and §8.9.4 object roots and pinned Mathlib paths, run from this package directory:

```bash
LEAN_BIN=/absolute/path/to/lean-4.35.0/bin \
LEAN_PATH=/absolute/path/to/checked/894/ordinary/build:/absolute/path/to/checked/894/internal/build:/absolute/path/to/checked/provider/build:/absolute/path/to/pinned/mathlib/build \
bash lc/check.sh
```

Use the actual full retained LEAN_PATH of the checked environment (the paths above are schematic). The original script checks Lean identity, sources and the exact 416 retained object fingerprints in effective import order before compiling a new module. A missing or mismatched provider stops it; no setup, download or earlier build is performed. It compiles only the 16 new modules into a separate temporary directory and compares the typed-client and named kernel transcripts. Keep §8.11.5's separate `CohenInternal` object directory off this path: some names coincide with §8.9.4 modules but their source and object identities differ. This new package has no such new module-name collisions.

The recorded verification was incremental; neither this publication nor the static checks claim another independent replay of the previous dependency closure. [Release manifest](RELEASE.sha256).
