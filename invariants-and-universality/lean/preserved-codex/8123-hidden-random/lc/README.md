# §8.12.3 · A prior random parameter permits recovery of each randomness-preserving output

Private incremental package for review. The printed statement and proof are in
`shalunov/math`, `090324d7b9085a9c23fcd40ee4a22ae4e5c66e93`,
`invariants-and-universality/Source/martin-randomized-intersections.tex`,
lines 226–279, label `martinlabel:t:lc`, verified Git blob
`452898cc37737ad80614c481679cdbc386b09e7e`.

## Entry points

* `import HiddenLC.Ordinary` gives `HiddenLC.hiddenRandomIndividual` for ordinary tapes and fair Haar measure.
* `import HiddenLC.Model` gives `HiddenLC.Internal.hiddenRandomIndividual_ad_dc` for every represented model with AD and DC, with thin exceptional set at each internal precision. The proof `HiddenLC.Internal.hiddenRandomIndividual` already works with the book's AD interface alone.
* `import HiddenLC.Projection` and `import HiddenLC.Separation` also expose the exact projected exceptional sets. Their ordinary Borel and null proofs and internal separation and thinness proofs are included.

`lc/Client.lean` typechecks both declarations at the printed heads using the original nominal APIs. In both, the conull choice of P precedes every r, G and V. The genericity oracles are the jump of B and the join of B with r, where B is the join of A with P. Randomness uses the join of A with V. Only V needs to be computed from B and G. No computation of r enters either hypothesis.

## Proof correspondence

1. For each forward program, Table and Colors build finite prefix observations and a charged row. Good and Covers allow a different last input for every requested color. Each table has one charge at width j+i+2, where j starts at zero and corresponds to printed level n=j+1. The retained first-success search uses the strict half-mass criterion on the prior cylinder. The test is relative to A and V.
2. Lottery and Success prove the ordinary exponential omission estimate for uniform coloring, followed by bounded averaging. Cover and TableReady use a finite switching injection in the model. Changing one cell to a missing color and recording its old value gives an omission bound of the color count divided by the number of trials for that color. A finite union and the internal averaging theorem give a successful table. The counts, words, tables and chosen depths all use the model's own naturals.
3. Ordinary and Exceptional exclude a larger event, in which the prefix counts diverge but no single committed table for the cylinder hits all targets. Density and strict half-mass contradict positive measure. Projection separately proves the hit relation open and the missed projection closed by compactness. Separation constructs the precise missed-target set as an object of the model. Each precise exceptional set is contained in the larger null event.
4. Genericity relative to B joined with the target yields a cylinder avoiding all selected hits at an avoided level. Jump genericity gives local dense totality. Dense, Regular, Range and FiniteRanges use separation of finite lists and computation from a cylinder with constant output to force arbitrarily many distinct prefixes at all sufficiently large depths under failure of recovery. Target, Ordinary and Model finish by contradiction and simultaneous exclusion over all program indices.

## Verification and pins

The successful stock kernel check ran `LEAN_NUM_THREADS=1 leanchecker -v HiddenLC` on the final 16 modules. `lc/evidence/Kernel.txt` lists the modules. The typed client passed with warnings treated as errors. `lc/evidence/Client.txt` records the printed signatures and 69 named axiom checks covering all 67 new theorems plus the actual shifted density and least-predecessor genericity providers. The only axioms reported are propext, Classical.choice and Quot.sound or a subset.

Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The local 8.9.4 base is `f137b3ea571d4c4b78c16b75da664819b1698ff1`. The published provider reference is `4388a9a6b6d838e22aac4fea3f09a6f4bc0159d1`, under `invariants-and-universality/lean/preserved-codex/894-alternating-products`. Both original source manifests and both object manifests match the published files byte for byte. Their fingerprints and the external manifest fingerprint are in `Public894.sha256`. The 48 ordinary and 111 internal object pins and the 257 external pins were checked against the effective warm paths. `Warm.sha256` collects these 416 fingerprints. `Modules.tsv` and `Imports.sha256` record the direct imports including the preflight and client. `Objects.sha256` records only this package's new objects.

The retained predecessor provider overlay used archive SHA-256 `61ab549080ffdcea6948ad4664176f499f1cb00e19cf4fcb450627299fa0ae14` with internal delta `b9c3746fac067f5acb4463e72d05adbbee275a9a573195bb4fcfca2ca35820bc`. Use this original provider overlay and §8.9.4 objects in the existing path. Avoid the separate §8.11.5 package with colliding internal module names.

## Reproduction

For a private object handoff, check `sha256sum -c lc/evidence/Objects.sha256` from the archive root. Prepend its build directory to the existing checked warm paths for direct imports. Source and log fingerprints are in `lc/evidence/Source.sha256`.

For an independent incremental source check, set LEAN_BIN to the absolute bin directory of the already installed Lean and LEAN_PATH to the existing absolute provider, §8.9.4 and Mathlib paths. Run `bash lc/check.sh`. It checks pin and source fingerprints, compiles just the 16 new files to a temporary directory, runs the typed client, and compares the named and kernel receipts. Original object fingerprints describe this handoff only. The recorded checks were run incrementally, and the script collects those commands for a fresh run. This package contains no old build output or dependency setup.
