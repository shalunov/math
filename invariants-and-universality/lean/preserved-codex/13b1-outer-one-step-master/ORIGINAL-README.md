# §13.B.1 · One-step outer master

This source delta proves well-foundedness transfer for the original candidate tree, wide predensity and a master condition with generic restriction and reading in the supplied transitive-set semantics. The numbered consistency result remains open.

[Theorem map and limits](CROSSWALK.md) · [Stage](src/IU13BOStage.lean) · [Ranked antichain](src/IU13BOAntichain.lean) · [Master restriction](src/IU13BOProjection.lean) · [Reader](src/IU13BOReader.lean) · [§13.B.2 interface](CONSUMER.md)

## Source and verification

Import `IU13BOStage` to reach all 22 new modules in [modules](modules). The 89 named theorems are in `IU13B.Outer`. [Audit.lean](Audit.lean) lists all roots and requests the principal theorem types. The [combined order](order), [closure](complete-closure.tsv), [import ledger](all-imports.tsv) and [stock roots](all-stock-roots) cover all 152 nonstock modules. Relative paths in the first 113 records resolve against BASE, the next 17 against TREE and the final 22 against this release. The first new module imports `IU13BTGroundTree`. The two earlier releases stay separate with their original sources and receipts.

| Directory variable | Unchanged release | Bytes | SHA-256 |
| --- | --- | ---: | --- |
| BASE | IU13B1-internal-tables-Lean435.zip | 452291 | `7a05a44bca7636b5fbdaa831b72e2647714f4037a749e90d3e81ea63bc5d9292` |
| TREE | IU13B1-finite-search-Lean435.zip | 77263 | `0537de4b631440b4e05a0c76c88a513b7c401df8828ca81eb50bfbe587f57871` |

[Provider comparison](logs/providers.log) and [object identities](logs/providers.tsv) record the original inputs. [Source validation](logs/source-check.log) verifies paths, digests, Git blobs and every import. The [strict build](logs/strict.log) uses trust level zero, disabled implicit variables, and warnings as errors. The [independent module checks](logs/named.log) cover the new modules. [KernelCheck](KernelCheck.lean) imports the new root, collects the dependencies of the theorem names from the audit, and independently checks their types by replay in an empty kernel. The [kernel log](logs/kernel.log) covers 25,051 declarations for 89 roots. [Types and axiom reports](logs/axioms.log) and [the audit](logs/audit.log) restrict dependencies to propext, Classical.choice and Quot.sound. [Comparison](logs/object-comparison.log) confirms the development and clean builds agree byte for byte.

## Reproduction

Use Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` with [this manifest](mathlib-manifest.json). In a fresh extraction set absolute stock paths in LEAN_PATH and LEAN_SRC_PATH. Export BASE and TREE as the paths to the two extracted release directories. Export VERIFIED_PROVIDERS as the colon-separated absolute directories containing their previously checked objects. The verification script compiles only the new modules and writes its own receipts in check/logs.

```sh
sha256sum -c MANIFEST.sha256
python3 check-sources.py
bash verify.sh
```
