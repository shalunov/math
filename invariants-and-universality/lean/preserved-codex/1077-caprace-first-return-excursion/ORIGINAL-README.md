# Caprace first returns and occurrence excursions

This delta is finite incidence support for §10.7.7. The endpoint module IU1077ExcursionReadback.lean contains bank_permutation, positive_first_return and occurrence_excursion. The namespace is IU1077.Cap.Development.Incidence.Sewing.Pattern.

## What is checked

1. IU1077BankPermutation extends the original bankMate by the identity on exactly the free sites. The resulting permutation B is an involution. J crosses an actual raw edge and then applies B.
2. IU1077ReturnWord takes returnWord a from the unique pair_certificate. The word has n = bankHops a bank letters and m = returnIndex a = n+1 raw letters, with 2*m ≤ D.ports.length. Every original Follows witness of the stated alternating colours between surviving addresses has this same word, hop count and partner.
3. IU1077ReturnTrace proves the indexed equations for all those letters by induction over the colours and the Follows witness. At stage k the raw arrival is rawMate of the kth J iterate. For k < n its actual bank mate is the next iterate. The last raw arrival is site (pair a).
4. IU1077ReturnInterior uses the original Nodup and interior-stem evidence. Every positive iterate before m is a stem. At m the bank action fixes the final raw arrival. IU1077FirstFreeReturn proves firstHit_iff for any supplied address b and time t. First hit at b occurs exactly for b = pair a and t = m. The one-step case is precisely a direct raw stroke.
5. IU1077ExcursionCuts and IU1077ExcursionSteps check an actual history on Fin (2*m+1). At each k < m the two moves begin with T and continue at the same literal normalBefore tag. The internal switch uses normal_bank and is reflexive exactly at a rear-to-front wrap with stem index zero. The free exit uses pre_sigma to end at site (rho a). The exit's before and after cuts are never assumed equal.
6. IU1077CertifiedExcursion tests a history locally using its initial slot, final sigma slot, T turns, internal bank lookups and last raw arrival. The test contains no partner, rho or minimality requirement. ExcursionTo.hit deduces positive first return. IU1077ExcursionUnique proves uniqueness and checks all adjacent OccurrenceMove steps. IU1077ExcursionReach proves the equivalent original word criterion and directed reachability of each prefix. With the final address b supplied, CertifiedExcursion tests the exit at sigma.symm b. Such a history exists exactly when b = rho a and t = m, and then it is unique.

This reverse identification is restricted to certified histories. The result places no restrictions on stem-only components, gives no converse for arbitrary OccurrenceMove paths, PreWeld or OccurrenceQuot, and performs no root merge. It makes no topological, planar, Euler, disk, CAT, hyperbolicity, group-existence or whole §10.7.7 claim.

## Evidence and inputs

Stock Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 were used. The immediate provider is IU1077OccurrenceReadback.lean, Git blob 1a1d5937b15e6b25f9d9c01569a3dc9926a55d79, shalunov/math commit 695071ce46b3a04821436a1c1b1ab726061400b3 under invariants-and-universality/lean/preserved-codex/1077-caprace-preweld-occurrence/src. The prior occurrence checks are pinned in occurrence-inputs.tsv. The original IU1077PreWeldReadback and IU1077BankPairing have Git blobs aeda8353847ff2d64d0a4a88b23931eac600be69 and 9fe9cf5a340ca594ee3e822429682496a649a7a9. All 225 frozen objects matched their recorded identities. No predecessor was rebuilt.

The new src Git tree is 934fdc4c63e8c2ad805b58e9afda84fe031028ad. ExcursionHeads.lean records the initial import and type check, with its receipt heads.log. The order file lists the eleven mathematical modules and the final audit. Each has a strict trust-zero build and a separate named leanchecker receipt. Audit1077Excursion checks 62 named theorem types and axiom lists and audits 145 declarations for closure and standard axioms across the eleven mathematical modules. The permitted axioms are propext, Classical.choice and Quot.sound.

Use the following commands to verify the original bytes and the source, object, import and receipt bindings without executing Lean.

    sha256sum --check --strict SHA256SUMS
    python3 verify-receipts.py

For a fresh build use a separate directory with src, order and verify.sh. Put the pinned compiler and leanchecker on PATH and the frozen input closure and Mathlib dependencies on LEAN_PATH. Run bash verify.sh there. The script writes new logs and uses a fresh object directory. This source and receipt archive excludes object files. Absolute paths in original logs identify the original check.
