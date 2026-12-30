# First-jump integration

Theorem A.4.5 (Edition XIII), complete formalization. Theorem 1, the first-jump interval corollary, strict interval and prescribed-generic consequence are proved for both the internal AD+DC model and the ordinary Borel-lift reading. Both printed readings are kernel-checked with only the three standard Lean axioms.

## Arbitrary degree maps under AD and DC

Import `FirstJump.ADMain`. The entry points are `FirstJump.Internal.first_jump`, `interval`, `strict_interval` and `prescribed`. The two main statements are [ADTheorem and ADInterval](FirstJump/InternalSpec.lean). The theorem has exactly the monograph's arbitrary model, AD, DC and ordinary degree map, followed by domination of the identity on a cone. For the interval result the hypothesis bounds the map by the jump on the same cone. The proof uses the first conclusion of A.4.3 only on the strict branch.

[ADClient](FirstJump/ADClient.lean) checks the statements directly on a total functional graph on the degrees. Its `two_tests` version quantifies over every local representative and uses arbitrary signed rational approximants and actual null differences. The fourth condition in `theorem1` uses the equivalent nonnegative version with a local representative. The [model guide](MODEL.md) and [§6 comparison](RECOVERY.md) describe the proof and the quarter-threshold specialization. This is a statement about the internal objects of each monograph model.

## Borel lifts

Import `FirstJump.Theorem`. The public declarations of this module are `FirstJump.borel : BorelTheorem`, `FirstJump.borel_interval : BorelInterval` and `FirstJump.borel_strict_interval`. The fully expanded types are checked again in [MainClient.lean](FirstJump/MainClient.lean) and printed in [the client log](receipts/MainClient.log). The four clauses are separate definitions in that client, and their equivalences are proved by `MainClient.theorem1`. The hypothesis on H is the existence of a measurable lift and domination of the identity on a cone. H acts on actual quotient degrees. No monotonicity, realizer for invariance or uniform choice of the test indices is required.

The oracle programs use index n for written level n + 1. The left-c.e. name uses two natural numerators and a positive denominator, allowing every signed rational. The first open set contains the given random. Only its difference from the second is required null. The second has budget 2^(-(n+1)). In particular membership of the random in the second open set is absent from the hypotheses.

[MainClient.prescribed and MainClient.witness](FirstJump/MainClient.lean) start from strict growth in the interval, quantify over all representatives and all generics meeting the specified dense opens, and use the **constant** approximation. They make no assertion about arbitrary approximations.

## Proof route

* [Statements](FirstJump/Statements.lean), [Ordinary](FirstJump/Ordinary.lean) and [Borel](FirstJump/Borel.lean) express the cone arguments and specialize the published relative randomness theorem.
* [MinimaBridge](FirstJump/MinimaBridge.lean) and [TransferBridge](FirstJump/TransferBridge.lean) connect the actual oracle tests and rational names. The reverse implication begins in [Theorem](FirstJump/Theorem.lean) with `tested_to_jump`.
* [ShiftedBridge](FirstJump/ShiftedBridge.lean) obtains the same selected family, clipped events and schedule used by the estimate. [EstimatesBridge](FirstJump/EstimatesBridge.lean) translates both prefix encodings, conditional averages and indexing conventions. The level is chosen before quantifying over tables of all input and output lengths.
* [Assemble](FirstJump/Assemble.lean) fixes the base for the entire graph and all continuous estimates before x. [Attainment](FirstJump/Attainment.lean) gives positive mass and one local program. [Recovery](FirstJump/Recovery.lean) derives the observation bounds and the exact effectively closed singleton. Positive evidence for an observation uses finite nested oracle answers. No individual null fiber is assigned an almost-everywhere property.
* The external producer also has a theorem under ambient NaturalAD. Its proof in Shifted/Degrees.lean chooses a global representative. The integrated Borel proof uses `iv_degree_borel`. The separate export check excludes `degree_selection_ad`, `shifted_ad` and `iv_ad`. The full environment replay includes auxiliary theorems in imported modules.

## Pins and replay

The following original manuscript checkpoint hashes are historical provenance only; they are not public replay inputs. The current printed theorem and the public Lean sources below suffice for the documented replay. The source and audit were read at original manuscript checkpoint revision `0ab11dc04a6ae2c4e722aa258edc30776b540ee8` under `martin/first-successor/2026-12-30`. SHA-256 of first-jump.tex is `f2e2992ad7eb83af74da45774fd253f76a45e0f5ab54f626a781ac500a6c757e`. SHA-256 of first-jump-audit.md is `41fcbbca2f1b36231acd20e3b8f9902453af455b5bc75f2516c291e2714385ac`. The public pin, stock pin, Lean and Mathlib versions are in [ABI.md](ABI.md).

From a clean copy of this directory on x86-64 Linux with git, curl, zstd, make, tar, unzip and Python 3, run

```bash
sha256sum -c RELEASE.sha256
sha256sum -c provider-sources.sha256
sha256sum -c receipts.sha256 model-receipts.sha256
sha256sum -c receipts/Source.sha256
bash bootstrap.sh
bash verify.sh
bash independent.sh
bash verify_model.sh
bash build_model_providers.sh
bash build_model_scalar.sh
bash verify_receivers.sh
bash build_model_transfer_majorants.sh
bash build_model_shifted.sh
bash build_model_compatibility.sh
bash build_model_majorants_adapter.sh
bash verify_selection.sh
bash build_model_audit.sh
bash verify_comparison.sh
bash build_model_prescribed.sh
bash verify_supplement.sh
bash build_model_estimates.sh
bash verify_ad.sh
sha256sum -c receipts/Objects.sha256
sha256sum -c receipts/Export.sha256
sha256sum -c model-receipts/receiver/Export.sha256 model-receipts/readback/Export.sha256
sha256sum -c model-receipts/{selection,supplement,ad}/Export.sha256
```

The bootstrap fetches the pinned public sources and dependencies. All original source providers and original checker receipts are included as ordinary files under [providers](providers/), verified by [provider-sources.sha256](provider-sources.sha256). The two archive-provenance tables preserve the original transport hashes as historical evidence. No source archive is required for the integrated public build. The build uses the Estimates producer's providers.sh for three temporary Brouwer import changes. These replace umbrella imports with explicit imports without changing proof bodies. The MIT license and original vendor sources are inside the Majorants provider. The earlier compat.sh and BrouwerImports.lean experiment is unused. All 17 Shifted object hashes agree with its standalone receipt.

The core source checkpoint is `78ddcfbf02682bd428db3cb543deed893b5ebcf7` in the integration checkpoint. [Source.sha256](receipts/Source.sha256) records the baseline sources with two subsequent script changes. The bootstrap now requests the full Mathlib cache before Coding and the Shifted build verifies the original object hashes. [Rebuild.txt](receipts/Rebuild.txt) records an isolated rebuild of all 35 receiving modules from the provider objects. All 129 object hashes agreed. [Named.txt](receipts/Named.txt) covers all 35 integration modules. [Kernel.txt](receipts/Kernel.txt) records fresh replay and type comparison for 63,339 declarations, including 2,308 in 121 FirstJump modules. The dependency table is [terms.tsv](receipts/terms.tsv). The exporter regenerates the large NDJSON locally. Its digest is [Export.sha256](receipts/Export.sha256). [Roots.tsv](receipts/Roots.tsv) records the requested 22 theorems and one definition. [Independent.txt](receipts/Independent.txt) records acceptance by Lean, Nanoda and Lean4Lean on 59,670 exported declarations. The only axioms are propext, Classical.choice and Quot.sound.

For the final model theorem see [the signature and axiom checks](model-receipts/ad/ADChecks.txt), [fresh replay](model-receipts/ad/Fresh.txt), [named replay](model-receipts/ad/Named.txt) and [independent export verification](model-receipts/ad/Independent.txt). The exact increment over the selection proof is recorded in [the model source manifest](model-receipts/ad/Source.sha256). The earlier isolated model rebuild covers 175 modules. The final proof adds 63 modules from the pinned Estimates producer and the two entry modules ADMain and ADClient.


## Source-only publication

The original final integration and Estimates archive hashes, nested manifests and earlier provider source hashes were verified before unpacking. The final publication adds the exact completed internal theorem, the final estimates, statement audit and prescribed-generic providers. No Lean proof body changed in this publication step; the only transport changes are public source-directory paths, documentation, manifest adaptations and lossless decompression of two dependency tables. The original checkpoint manifests and all proof-check receipts are preserved. No redundant all-source cold rebuild was performed for publication. The completed internal proof uses actual model AD+DC, not an ambient axiom of determinacy or selection of global representatives. 
