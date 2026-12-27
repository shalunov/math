# §13.B.1. Reflection, preservation, and graph tests

This is a scoped proof release. There is no proof of the numbered theorem in this archive. See CROSSWALK.md for the exact boundary. The 50 new modules contain 169 named theorems and 108 definitions and structures. They occupy 173642 bytes before compression.

## Source and objects

* SOURCE-DELIVERY.tsv gives the dependency order of all 312 nonstock modules, with revision in shalunov/math, path, Git blob, source SHA-256 and compiled object SHA-256. Rows marked delta are included as Lean source in src. All 262 providers are unchanged public dependencies. Only the new source and verification material are packaged.
* The first 152 modules belong to the original one-step master closure. The reference revision is fd5bd4c3f38b8f17d3a936218ebc4e7fdb6a8395 under invariants-and-universality/lean/preserved-codex/13b1-outer-one-step-master. Its complete-closure.tsv has Git blob e159e1e5bc0a959e2ead25057f683e9d6229cd68. The two files in pins give the earlier delivery and the 22 outer sources. The additional 110 public providers are pinned in stock-pins.tsv in module, revision, path, blob, source SHA-256 and object SHA-256 order. The latter file has no header.
* complete-closure.tsv records local layout, lengths and imports. Use SOURCE-DELIVERY.tsv for the resolved public source paths, including entries originally recorded as local deltas. providers.tsv binds each existing source to its compiled object. all-imports.tsv gives 684 import edges and all-stock-roots lists 66 distinct stock imports. order lists all modules and modules lists just the 50 new ones. terminals lists the six modules imported by Audit.lean.
* Lean 4.35.0 on x86_64 Linux, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679 and its lake manifest are pinned. No compiled objects or downloaded caches are distributed.

## Checking the delivery

Run the following in the extracted archive directory.

    sha256sum -c MANIFEST.sha256
    sha256sum -c sources.sha256
    python3 audit.py logs/final-axioms.log

To replay the new proofs only, use a clean extraction and the verified provider objects. Point BASE, TREE, OUTER and PUBLIC to the four source roots denoted by those tokens in complete-closure.tsv. OUTER also needs the unchanged one-step master complete-closure.tsv named above. Set VERIFIED_PROVIDERS to a colon-separated list of object directories containing exactly one matching object per provider. LEAN_PATH and LEAN_SRC_PATH must have the pinned Mathlib and stock package paths. Export these variables and put the stock Lean tools on PATH. Then run

    bash verify.sh
    python3 identity.py

The script runs prep.py in compare mode before compiling any new source. It verifies source identities, object hashes, direct dependencies, order and audit roots. identity.py checks the combined delivery against the resulting new objects. Both scripts run without the development flag that wrote the original manifests. For the optional diagnostic type report, use the same check and provider paths as verify.sh and run Lean on Boundary.lean.

## Receipts

The actual check proceeded in two batches. logs/strict.log and logs/named.log cover the first 41 modules in checked-list. logs/supplement.log and logs/named-supplement.log cover the remaining nine. Each strict record uses trust zero, a single worker, both implicit-variable options disabled, and warnings as errors. Each named record runs stock leanchecker -v. The final source and identity checks cover all 50. The original sources and receipts were checked for changes without re-elaborating their proof files.

logs/final-axioms.log gives the types and individual axiom reports. logs/final-audit.log validates the complete set of 277 roots. KernelCheck.lean is a standalone tool. It takes the dependencies of those roots and uses Lean.Replay to check them from an empty kernel. logs/final-kernel.log records 25917 declarations, with only propext, Classical.choice and Quot.sound as axioms. logs/boundary.log records the literal consistency definition and the consumer contracts. The read-only source and object checks are recorded in logs/closure.log and logs/originals.log.
