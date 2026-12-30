# First-jump integration

Theorem A.4.5 (Edition XIII), checked formalization to date. The Borel-lift theorem, the interval corollary and the prescribed-generic conclusion have been proved in Lean. The arbitrary-map AD theorem remains open in this integration. The general internal reverse implication remains open, so no whole-result coverage credit is claimed.

## Exact statement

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

The private source and audit were read at original manuscript checkpoint revision `0ab11dc04a6ae2c4e722aa258edc30776b540ee8` under `martin/first-successor/2026-12-30`. SHA-256 of first-jump.tex is `f2e2992ad7eb83af74da45774fd253f76a45e0f5ab54f626a781ac500a6c757e`. SHA-256 of first-jump-audit.md is `41fcbbca2f1b36231acd20e3b8f9902453af455b5bc75f2516c291e2714385ac`. The public pin, stock pin, Lean and Mathlib versions are in [ABI.md](ABI.md).

From a clean copy of this directory on x86-64 Linux with git, curl, zstd, make, tar, unzip and Python 3, run:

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
sha256sum -c receipts/Objects.sha256
sha256sum -c receipts/Export.sha256
sha256sum -c model-receipts/receiver/Export.sha256 model-receipts/readback/Export.sha256
```

The original archive sources are now uncompressed, under [providers](providers/). The transport manifest checks these public source directories; original archive digests and manifests are kept as historical evidence, not as downloadable or required archives. Proof bodies are unchanged. The pinned public dependencies are fetched by the bootstrap. The build uses the Estimates producer's providers.sh for three temporary Brouwer import changes, replacing umbrella imports with explicit imports without changing proof bodies. The MIT license and original vendor sources are included in the Majorants source tree. No second full cold rebuild was performed for publication; original check receipts are reproduced here verbatim except the compression removal for the dependency table and corresponding packaging manifest updates. The independent run is optional for readers who only want source hashes. Do not mistake the source-only copy for a fresh rebuild.

The core source checkpoint is `78ddcfbf02682bd428db3cb543deed893b5ebcf7` in the integration checkpoint. [Source.sha256](receipts/Source.sha256) records the baseline sources with two subsequent script changes. The bootstrap now requests the full Mathlib cache before Coding and the Shifted build verifies the original object hashes. [Rebuild.txt](receipts/Rebuild.txt) records an isolated rebuild of all 35 receiving modules from the provider objects. All 129 object hashes agreed. [Named.txt](receipts/Named.txt) covers all 35 integration modules. [Kernel.txt](receipts/Kernel.txt) records fresh replay and type comparison for 63,339 declarations, including 2,308 in 121 FirstJump modules. The dependency table is [terms.tsv](receipts/terms.tsv). The exporter regenerates the large NDJSON locally. Its digest is [Export.sha256](receipts/Export.sha256). [Roots.tsv](receipts/Roots.tsv) records the requested 22 theorems and one definition. [Independent.txt](receipts/Independent.txt) records acceptance by Lean, Nanoda and Lean4Lean on 59,670 exported declarations. The only axioms are propext, Classical.choice and Quot.sound.

## Model boundary

[InternalSpec.lean](FirstJump/InternalSpec.lean) states the two arbitrary-map targets over IU823FO.Model with AD M, DC M and RR.Internal.DegreeMap. They are definitions of targets. [AD.lean](FirstJump/AD.lean) proves the first implication and the reduction of the interval case to shared randomness. [INTERNAL.md](INTERNAL.md) gives the internal provider interfaces. The ambient Borel theorem above does not settle these targets.

[MODEL.md](MODEL.md) documents a further development of Section 6. The internal forward chain and the Section 6 recovery through the jump are checked. [EstimateReceiver.recover](FirstJump/EstimateReceiver.lean) uses the internal Minima, Coding and Scalar providers. The included later internal Transfer, Majorants, Shifted and compatibility/grid adapters establish the actual family and grid stages; final quantitative estimate integration and whole reverse implication are not included as completed claims. The ordinary theorem makes no use of these hypotheses.


## Additional independently checked internal components

Source-only checkpoints: [Minima](providers/FirstJump-Minima-Internal/), [Coding](providers/FirstJump-Coding-Internal/), [Scalar](providers/FirstJump-Scalar-Internal/), [Transfer](providers/FirstJump-Transfer-Internal/), [Majorants](providers/FirstJump-Majorants-Internal/), [Shifted](providers/FirstJump-Shifted-Internal/), [Transfer compatibility](providers/FirstJump-Transfer-Compatibility/), and [Majorants receiver adapter](providers/FirstJump-Majorants-Receiver/). Each contains its exact Lean modules and checker receipts. The selected-family construction and adapters use the actual model providers; they are not in themselves the remaining general theorem. For independently checked component reproduction, follow the corresponding package recipes with sibling public source paths and the explicitly pinned A.4.3 provider. The integrated Borel route above is the supported complete reproduction (some original standalone producer commands still refer to historical archive transport, whose contents are now the sibling source directories).

## Scope of publication verification

Original integration file manifest and source archive checks were verified before unpacking. Every published Lean file has identical bytes to its original verified checkpoint. Original hashes are retained in `ORIGINAL-PROVENANCE.sha256`; those rows describing packaging-only changes are historical, not assertions about the transformed public file. Where a package manifest has a suffix `.original`, it records the exact prior manifest, while the current manifest describes the unpacked release. Receipt digests concern their original checker execution. No new all-source cold build or final arbitrary-model theorem is claimed.
