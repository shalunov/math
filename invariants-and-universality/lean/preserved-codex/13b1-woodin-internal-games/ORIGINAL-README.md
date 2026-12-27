# §13.B.1 — Woodin preservation and the internal games

This source package is a scoped continuation. It does not establish IU13B1.Large.Printed. The preserved target, the proved endpoints and the remaining input types appear in Boundary.lean and logs/boundary.log. CROSSWALK.md identifies which steps of the printed proof are checked.

## Verification

All 142 new modules compiled under Lean 4.35.0 with trust level zero, both implicit modes disabled and warnings as errors. The named stock leanchecker ran on each. Fresh.lean started with the five unchanged direct imports in bases and replayed the 687 new declarations needed by all 609 explicit roots. It compared their types to the compiled types and rejected new axioms and unsafe or partial declarations in that closure. The 472 explicit theorems and 137 other declarations used only Classical.choice, Quot.sound and propext. No old module was rebuilt or included as a fresh root.

* logs/strict-N.log and logs/named-N.log are the unedited batch transcripts. Two isolated development leaves were superseded before any downstream consumer. IU13BDyFamily was strengthened in batch 2 after batch 1. IU13BProjWords had a helper renamed to PrefixFits in batch 5 after batch 4 to avoid a name collision. The earlier two checks remain visible. identity.py checks the exact two positions and the final ordered subsequence, including both final source and compiled hashes.
* logs/development.log binds the checked source and compiled object of each final module to the original development directories. logs/identity.log verifies all 588 source and object identities. logs/stock.log records the stock Lean commit and byte comparison of the Mathlib sources, toolchain file and manifest against the distribution of Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
* Audit.lean and logs/audit.log record each type and its axiom closure. logs/axioms.log, logs/fresh.log and logs/ties.log check the axiom set, fresh replay and declaration coverage. All four terminal modules are listed in terminals.

## Resolved inputs

The ordered manifest SOURCE-DELIVERY.tsv includes the public shalunov/math revision and blob for each of 262 public sources, followed by 50 PREVIOUS, 134 PREVIOUS134 and 142 delta rows. The delta paths are relative to this root. The two previous roots are the following retained packages.

* PREVIOUS is IU13B1-reflection-preservation-Lean435.zip, 255699 bytes, SHA-256 5d829308dbb2c12c6b891411954c0da1c48c2fafc988741723947f51c90f68df.
* PREVIOUS134 is IU13B1-critical-names-and-projection-Lean435.zip, 436625 bytes, SHA-256 ed774460b718e09ccefcbe039e4e6a82a334461db9f6eefe9aff50ce9144ab4e.

Those inputs are referenced by identity and are not duplicated here. The 142 current sources under src total 455988 bytes. complete-closure.tsv records lengths and immediate imports. Use SOURCE-DELIVERY.tsv for public paths. all-imports.tsv records 1035 direct imports, including stock dependencies. order gives the full module order and modules gives the new-only order. The Mathlib project manifest is in PREVIOUS.

## Reproduction

For an offline check of this package, run these commands at its extracted root.

    sha256sum -c MANIFEST.sha256
    sha256sum -c sources.sha256
    python3 axioms.py logs/audit.log
    python3 tie.py

For a strict new-only rebuild, use a clean extraction. Set PREVIOUS_ARCHIVE to the PREVIOUS134 zip. Set LEAN_PATH and LEAN_SRC_PATH to the pinned provider and stock object and source roots, respectively, with the normal module directory layout. Put the pinned Lean binaries on PATH. Run bash reproduce.sh. The script adds the new check and src directories, verifies the package before writing build output, and compares object hashes with the original receipts. The numbered transcripts remain intact.
