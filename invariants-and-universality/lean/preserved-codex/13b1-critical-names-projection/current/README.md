# §13.B.1 — critical points, name interpretation and Borel projection

This is a scoped Lean proof delivery. The relative consistency result remains open. CROSSWALK.md identifies the checked endpoints, their exact scope and the first outstanding proof obligations. Boundary.lean and logs/boundary.log give the types of the target and the imported and new interfaces.

## Contents and source identity

* The 134 new Lean sources in src total 485240 bytes. The terminals are IU13BWExtension, IU13BGmSepGames and IU13BLzIntervalsReduction. They reach all 556 named theorems and 161 other explicit declarations.
* SOURCE-DELIVERY.tsv binds the 446 nonstock modules to paths, revisions, Git blobs, source SHA-256 digests and actual object SHA-256 digests in dependency order. The 262 public rows use shalunov/math. The 50 PREVIOUS rows use the already retained IU13B1-reflection-preservation-Lean435.zip, 255699 bytes, SHA-256 5d829308dbb2c12c6b891411954c0da1c48c2fafc988741723947f51c90f68df. PREVIOUS denotes its extracted root. The 134 delta rows are the new source in this archive. No previous proof sources, prior archives or object files are included.
* Use SOURCE-DELIVERY.tsv for resolved public pins. complete-closure.tsv also gives lengths and immediate imports, preserving historical local path tokens for previous public rows. order gives the full sequence. modules is the new-only sequence. all-imports.tsv has 862 direct import edges. imports.tsv lists the new edges. all-stock-roots gives the 67 stock imports. bases supplies the unchanged direct imports for the fresh kernel check.
* The toolchain is Lean 4.35.0, x86_64 Linux, eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The Mathlib pin is 56a005855ea17e0b0958f73ec801ae140b0a1679. The previous archive contains its lake manifest. logs/stock.log records the comparison of 9222 installed source, manifest and toolchain files to the Mathlib distribution. manuscript.tsv fixes the book source.

## Receipts

The original verification ran in eight incremental batches. The logs/strict-N.log files include commands and paired source/object digests. The logs/named-N.log files record stock leanchecker -v for each new module. logs/development.log records equality between the development files and the separate strict build for every new source and object.

logs/audit.log contains the individual type and axiom output. logs/axioms.log records the exact accepted set, Classical.choice, Quot.sound and propext. logs/fresh.log records fresh kernel replay of the 848 declarations in the new closures of all 717 roots over the 19 unchanged direct inputs. Fresh.lean checks the replayed types against the compiled ones. logs/identity.log and logs/ties.log check the dependency links, module sequence and root coverage. The existing provider proofs were neither re-elaborated nor included in the new replay set.

## Checking

In the extracted root the following checks use only the archive.

    sha256sum -c MANIFEST.sha256
    sha256sum -c sources.sha256
    python3 axioms.py logs/audit.log
    python3 tie.py

For a full reproduction use a clean extraction. Put the pinned stock Lean tools on PATH. Set PREVIOUS_ARCHIVE to the retained prior ZIP. Set LEAN_PATH to the verified provider object roots and pinned stock package roots, and LEAN_SRC_PATH to the corresponding source roots. For a module with dots, use namespace subdirectories in the normal Lean layout. Point the two paths at the same sources and objects as in SOURCE-DELIVERY.tsv. The script prepends this delta's own check and src directories. Run

    bash reproduce.sh

This compiles only the new modules and creates new verification logs in that extraction. identity.py uses the packaged numbered batch receipts to compare the original compiler output with the resulting objects. A digest change needs separate inspection. The checked source bytes and original receipts remain available in the archive.
