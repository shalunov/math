# §8.10.1 · A fixed quotient tuple in ZF + AD

**Scope.** This packet checks the internal initial-array step of the printed proof on lines 1585–1588 and its quotient and prefix identities. The theorem about negligible cylinders and Borel heads remains open in the ZF + AD interpretation. The earlier ordinary theorem is unchanged.

The entry point is [IU8101.FO.fixed_tuple_array](src/IU8101ADPrefix.lean#L113). Given a single tuple of classes, it produces one array of points in the model, together with an internal sequence of all of its finite restrictions. It proves that these restrictions represent the projected tuples and agree with one another. Any prescribed representative of a head can be retained while the remaining coordinates stay as in the initial array. This assertion is independent of section size. It does not decide whether any continuation test is passed.

[The crosswalk](SCOPE.md) records the exact inputs, the model and the next missing theorem. [The manuscript excerpt](printed/8.10.1.tex) is lines 1514–1633 from the accompanying unmodified manuscript file. [Recent coverage](printed/Recent-coverage.md) line 722 identifies the prior ordinary result and its scope.

## Evidence

- [Dependency order](final/dependencies.tsv) lists all 2,398 loaded modules with direct predecessor rows and source digests. The 20 required public sources and four new modules are present. The other 2,374 modules are stock Lean sources. The [public file identities](final/public.tsv) include exact Git revisions, paths, blobs and hashes. Empty archive paths denote scope references only. The upstream manifests are under [provenance](provenance/).
- [Build and replay receipts](final/checks.tsv) record source and object hashes and the raw log hashes. Only absent import objects were generated. Every new source passed Lean 4.35.0 at trust zero with automatic implicits off and warnings as errors. Each passed independent named module replay. The [toolchain receipt](final/toolchain.log) and [pins](final/pins.tsv) identify the Lean and Mathlib checkout. These proof modules need no Mathlib import.
- [Named kernel audit](final/Kernel.raw) reports all 42 new theorem proof terms. [Axiom audit](final/Axioms.raw) covers 64 declarations. Three have no axiom dependencies and the other 61 use only propext, Classical.choice and Quot.sound. The logs bind the audit scripts and output to the four objects. The axiom audit records direct dependencies and the signatures of the imported choice theorem and new endpoints.
- Run `python3 verify.py` in this directory for a local, read-only check of all included digests, source order and successful receipt bindings. An optional `--git-dir` argument names a bare shalunov/math repository containing the two exact commits. An optional `--lean-src` argument names the source directory containing Init/ and Lean/ from the pinned Lean checkout. Neither verification mode runs Lean or contacts the network.

This source packet contains no compiled objects. The ordinary §8.10.1 proof, its category and measure components and its original archive were neither regenerated nor repackaged.
