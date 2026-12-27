# Invariants and Universality, §13.B.1

**Scoped checked result. The numbered theorem remains open.** The [printed claim](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L3393-L3407) starts with consistency of ZFC with a Woodin cardinal and a measurable above. It asks for consistency of a single ZFC model satisfying the universal Borel section and continuous graph tests both on Cantor space and on the usual real line, with both Khezeli consequences. This package proves local steps of the forcing argument and identifies the next missing transfer. It does not deduce a transitive model from syntactic consistency.

[Theorem crosswalk](CROSSWALK.md) · [Stage theorem](src/IU13BStageFactor.lean) · [Analytic test](src/IU13BWitnessBridge.lean) · [Dependency order](complete-closure.tsv)

## What changed

Import `IU13BWitnessBridge` to reach every new theorem. The main theorem `IU13B.Factor.stage_factor` derives the three original tables, fixed endpoint enumeration, first and triple orders, the two names for the second forcing, inverse filter projections and antichain stability. Its inputs are transitivity of the given ground, the earlier ground and sequence fragments, Separation and Replacement. `IU13B.Arith.absolute` and `execution_abs` give the exact readback statements. `IU13B.Factor.analytic_test` uses the previous public analytic failure theorem. The outstanding inference at line 3436 is to transfer nonfailure from old finite labelled lists to all lists in the outer universe and its forcing extensions.

## Source custody

The 35 new proof modules occupy 149,569 bytes. The 78 previous providers are preserved under [prior](prior/) with their original manifests, source, scripts and receipts. This includes the immediately preceding 13 modules and the earlier 18-module package. The [public pins](logs/pins.tsv) record the immutable manuscript and an additional check against [canonical coverage](https://github.com/shalunov/math/blob/1202e0b7727c81a67ca4be2a1928f6b282210830/invariants-and-universality/lean/Recent-coverage.md). The two original consumers and the atomic-ground and two-game endpoints match the entries in [complete-closure.tsv](complete-closure.tsv). A dash in the commit field denotes a local unpublished source. The Wadge proof is unchanged.

[complete-modules](complete-modules) gives the 35 new modules in build order. [complete-closure.tsv](complete-closure.tsv) gives the exact bytes, SHA-256 and Git blob IDs for all 113 nonstock proof modules. [all-imports.tsv](all-imports.tsv) records every import line, including repeated and public meta imports that are omitted in some inherited dependency summaries. [all-stock-roots](all-stock-roots) includes these meta dependencies. No compiled objects are distributed.

## Independent reproduction

Use stock Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` with [its recorded manifest](mathlib-manifest.json). Start in a fresh extraction, with absolute stock paths in LEAN_PATH and LEAN_SRC_PATH. With those packages already installed, verification is offline.

```sh
unset VERIFIED_PROVIDERS
sha256sum -c MANIFEST.sha256
python3 check-sources.py
bash verify-all.sh
```

The recorded run reused exactly the previously compiled 78 provider modules. A fresh output directory received the 34 modules through StageFactor and then the WitnessBridge module. The offline fallback builds providers from the included sources in the recorded order. Only the 35 new modules are the subjects of the named replays. The two replay tools visit all declarations reachable from the new roots in separate empty kernel environments, reject unsafe or partial dependencies and compare the replayed theorem types. The allowlist consists of propext, Classical.choice and Quot.sound. Neither verification program is imported by the proofs.

| Check | Modules through StageFactor | WitnessBridge |
| --- | --- | --- |
| Strict compilation, trust zero, warnings as errors | [strict.log](logs/strict.log) | [bridge-strict.log](logs/bridge-strict.log) |
| Named module replay | [named.log](logs/named.log) | [bridge-named.log](logs/bridge-named.log) |
| Types and axiom output | [axioms.log](logs/axioms.log) | [bridge-axioms.log](logs/bridge-axioms.log) |
| Exact axiom audit | [audit.log](logs/audit.log) | [bridge-audit.log](logs/bridge-audit.log) |
| Empty kernel and type comparisons | [kernel.log](logs/kernel.log) | [bridge-kernel.log](logs/bridge-kernel.log) |

The [object comparison](logs/object-comparison.log) compares the incremental and fresh compile outputs byte for byte. The [source receipt](logs/source-check.log) checks module order, owner bytes and import coverage.
