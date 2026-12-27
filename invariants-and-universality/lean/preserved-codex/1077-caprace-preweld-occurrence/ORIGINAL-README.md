# Caprace incidence before the root weld

This source delta for §10.7.7 gives the finite occurrence presentation of the pre-weld quotient on the original Pattern D. All mathematical declarations live in IU1077.Cap.Development.Incidence.Sewing.Pattern. The three bundled statements are occurrence_rotation, before_fibers and occurrence_presentation in IU1077OccurrenceReadback.lean.

## Construction

1. IU1077OccurrenceBlocks transports cyclic successor and predecessor through blockIndexEquiv. The exterior advances in the rendered order, hence takes a predecessor on the original perimeter. The proofs include wrap, singleton and the literal equality normalAfter i = normalBefore (blockNext i).
2. IU1077OccurrenceMoves uses the unique original raw stroke supplied by raw_total. Its symmetry and uniqueness give the involution rawMate. The permutation T applies rawMate and then blockNext. OccurrenceMove allows a T step or a change of occurrence at an equal normalBefore tag. Both descend through RawOnly.
3. IU1077BeforeTags, IU1077BeforeRanks and IU1077BeforeBoundary prove coverage of every nonroot tag and classify its actual occurrences. Exterior tags have a unique slot. Face tags determine the face and the local rank k. In a face of stem width w the slot k is always present. Exactly when 0 < k ≤ w, there is one further slot 2*w+3-k. Absolute ranks add the face offset. Rank w is the initial rim corner. Rank zero and the other two rim corners have one slot each, and for w = 0 the triangle has no double slots.
4. IU1077OccurrenceLift proves rawOnly_occurrence_iff by lifting each seam between arbitrary representatives with a same-cut step on either side of a T step. For transitivity the intermediate tag cannot be the root, so it has an occurrence.
5. IU1077OccurrenceEquiv proves nonrootEquiv and occurrenceEquiv. The full presentation is (D.OccurrenceQuot ⊕ Unit) ≃ D.PreWeld. The Unit summand is the isolated original root. If D.ports is empty, there are no occurrences, faces or exterior slots and only the root remains.
6. IU1077OccurrenceSwitch identifies distinct equal-cut slots as blockNext (frontPos u t) and rearPos u t, in either order. IU1077OccurrenceReadback collects the results with the quotient maps in both directions.

Which T excursions and local switches merge surviving rho cycles or strict-stem residuals remains open. There is no reverse rho criterion, root welding, geometric or topological conclusion, Euler or disk result, CAT or hyperbolicity claim, group existence proof or completion of §10.7.7 here.

## Inputs and checks

The immediate provider is IU1077PreWeldReadback.lean, Git blob aeda8353847ff2d64d0a4a88b23931eac600be69 under shalunov/math commit 30d59586891059d373b042d21da6669b9f3428a3 in invariants-and-universality/lean/preserved-codex/1077-caprace-raw-rotation-preweld/src. The preweld-inputs.tsv table pins the previous manifests. All 215 frozen input objects matched receipts/inputs.tsv. No predecessor proof was rebuilt. The toolchain is stock Lean 4.35.0 with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. See toolchain.txt and receipts/stock.sha256.

OccurrenceHeads.lean is the initial type check of the input declarations. Its receipt is heads.log. The order file lists the nine new mathematical modules followed by Audit1077Occurrence. Each has a strict trust-zero compiler receipt and a fresh named leanchecker receipt. The audit records the types and axiom dependencies of 56 named theorems and checks closure and axiom dependencies for 102 declarations across the nine mathematical modules. Allowed axioms are propext, Classical.choice and Quot.sound.

The src Git tree is fa94352dd741d593a2e1db8d3a923e46959e0555. The tables sources.tsv, receipts/imports.tsv and receipts/checked.tsv bind the original inputs, source, objects and logs. This archive contains ordinary sources and evidence only. The commands below check the bytes and receipt bindings without invoking Lean.

    sha256sum --check --strict SHA256SUMS
    python3 verify-receipts.py

For a fresh build, use a separate directory containing src, order and verify.sh, with the pinned compiler and leanchecker on PATH and the frozen input closure and Mathlib dependencies on LEAN_PATH. Run bash verify.sh there. The script writes fresh receipts and uses a fresh object directory. The original logs retain the absolute paths of the original check.
