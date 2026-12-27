# Source custody and replay guide

The delivery consists of the paths in `SHA256SUMS` and the index itself. It preserves the exact new Lean files under their logical module names. The local object cache and unsuccessful drafts are outside this set. Every entry in `manifest/whole-order.tsv` with an origin other than `new` references an external provider.

## Dependencies

1. Use Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its lake-manifest pins. The binary fingerprints are in the retained Histories1796 toolchain ledger.
2. The immediate retained input is `Histories1796`, checksum-index SHA-256 `a2c5d08670ae518da686e5ed02f67914332945e6068207f8230375384f0905fd`. Its `REPLAY.md`, `manifest/import-order.tsv`, `manifest/providers.tsv`, `upstream/closure.tsv` and `gch/closure.tsv` identify the ordered sources and the inherited Positive1796, internal topology and constructible GCH providers. The Positive1796 checksum-index SHA-256 is `0af6403044bd07b6f5018969522cd2cffb4488380ebde327b3e6040dd41c55be`. `manifest/external.tsv` gives hashes of external ledgers. A named external digest refers to the input in the stated depot.
3. The analytic imports are `GroupUniversality`, `ClarksonBanachHost` and `Hilbert` in that order. `manifest/analytic.tsv` records the public pin, path, Git blob, source and original object SHA-256 and direct imports for each. The checked objects were used directly.
4. `manifest/whole-order.tsv` is the topological order extracted from the environment of the final audit, with resolved object paths and hashes. Its 4,831 proof entries include all 94 new proof modules, 547 inherited project modules, the three analytic imports and 4,187 standard modules. There are 722 additional standard modules for the Lean audit. The closure resolver checked all 3,950 common entries against the predecessor ledger for source hash, object hash and direct import list. The column `role` distinguishes the theorem's imports from dependencies needed only by the audits.
5. `manifest/new-source.tsv` gives the actual successful build order for all 109 new modules, including the 15 audits. The literal direct imports are recorded separately from the elaborated imports. `manifest/providers.tsv` lists the external inputs, omitting the new modules. The printed source and secondary comparison pins are in `manifest/pins.tsv`. The ambient §17.9.5 donor is a comparison only.

## Checks

The recorded local commands and exit codes are in `logs`. Each source had warning-as-error compilation at trust level zero and a separate verbose kernel replay with the exact module name. `receipts/checks.tsv` records the two exit codes and SHA-256 of source, object and both logs. `receipts/coverage.tsv` matches each proof module to a named audit. `receipts/axioms.tsv` reports every named theorem. The complete output of each stock axiom collection remains in the corresponding audit log.

To reproduce in an independent build directory, resolve the provider object paths first. Put an empty output directory first in LEAN_PATH, followed by the pinned provider paths, preserving the order in `env` and `env-whole` after mapping local paths. Use the original `src` directory as the working directory for compilation. For each module in `manifest/new-source.tsv`, set `module` to its first column and `out` to the absolute output directory. The two commands are

```bash
lean --trust=0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/$module.olean" "$module.lean"
(cd "$out" && leanchecker -v "$module")
```

The scripts `check` and `check-whole` retain the original build paths and protect successful logs. The latter adds the three analytic providers for the endpoint and its audit. The audit generators and metadata scripts are preserved for provenance. The compiled audit sources already appear in the ordered manifest.
