# §8.10.1 · Joint internal finite detection

Import **IU8101Printed**. The only new theorem is `IU8101.FO.printed_finite_detection_8_10_1`, at line 11 of `src/IU8101Printed.lean`. Both original conclusions are under the same internal model, AD and one CBER hypothesis. The probability assertion ranges over every supplied bank of row laws, with product existence and uniqueness proved. See `SCOPE.md` for the manuscript crosswalk and `final/Expanded.raw` for the actual type and definitions read from the compiled modules.

## Verification of the joint source

| Evidence | Selector |
|---|---|
| Source and receipt digests, including Git blobs | `final/targets.tsv` |
| Stock Lean 4.35.0 at trust zero with both forms of implicit introduction disabled and warnings as errors | `final/strict.log` |
| Independent named replay of IU8101Printed only | `final/leanchecker.log` |
| Direct use of both original theorem constants and independent kernel submission of the new theorem under a fresh name | `audit/Kernel.lean`, `final/Kernel.log`, `final/Kernel.raw` |
| Axioms and transitive support of the joint theorem | `audit/Support.lean`, `final/Support.log`, `final/Support.raw` |
| Literal telescope, original predicates and prefix identities | `audit/Expanded.lean`, `final/Expanded.log`, `final/Expanded.raw` |

The theorem depends on propext, Classical.choice and Quot.sound in Lean's metatheory. The traversal from the joint theorem reached 3,548 declarations. It found the original internal AD and real-choice theorems and no reference to unrestricted internal DC, its selection lemma or the DC form of Lusin–Novikov.

## Input identities

The compiled import closure has 3,748 modules. `final/headers.tsv` gives raw header imports, collected by `audit/Imports.lean` with receipt `final/Imports.log`. `final/dependencies.tsv` gives complete source and object SHA-256s and deduplicated direct import row numbers in topological order. Toolchain paths use the stock Lean repository's src directory, including src/lake, or the package root of the indicated checkout. Toolchain and package pins are in `final/toolchain-pins.tsv` and `final/toolchain.log`.

`final/source-order.tsv` gives the ordered 443 original shalunov/math input modules plus the single new theorem module. Each input uses its actual immutable revision, repository path, Git blob, SHA-256, compiled SHA-256 and immediate book imports. All 124 shared providers agree across the two input manifests. All 41 category modules and the shared imports were already loadable. The 208 remaining public prerequisites and the 70 probability modules lacked local objects. They were compiled for import only from unchanged exact source. All 278 resulting object hashes match the original manifests, including the entire probability arm. No existing theorem was independently replayed in this run.

`final/ingress.tsv` records successful flags and local compiler log digests for those missing objects. Two older dependencies required their original compiler settings. IU823Scope's unused hypotheses triggered diagnostics under warnings as errors, and IU862NativeSectionMeasure uses implicit binders. Both historical settings are documented in the sources pinned by `final/references.tsv`. Neither exception applies to the new source or audits.

`final/original-verification.tsv` binds the original category and probability receipt identities and their public representations. Some public files normalize the original workspace prefix, and large files were split without changing line boundaries. The original member and published component digests are distinct columns. The original manifests and published receipt components were checked before assembling this packet. `final/references.tsv` also identifies the original manuscript, ordinary ZFC theorem, receipt indexes and shared chart manifests. No earlier proof packet or compiled object is included.

After extraction, `python3 verify.py` checks the manifest, import order, named receipts, dependency identities and output bindings offline. This check does not run Lean or contact remote services.
