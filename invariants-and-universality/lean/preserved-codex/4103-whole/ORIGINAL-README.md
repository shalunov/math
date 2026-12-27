# Corollary 4.10.3 — Simultaneous attainment under determinacy

**Proved** by IU4103.simultaneousAttainment in src/IU4103SimultaneousAttainment.lean. The theorem has the expanded conclusion and checks directly against IU4103.target with its ordinary universe parameter and membership instance.

[Manuscript statement and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/transfinite.tex#L2259-L2282), label tf:adattain, Git blob fc454b516fbc30a9249f198e884834b05e649cd6. The governing hypotheses and notation are at lines 2128–2133 and 2195–2257.

## Scope

The membership structure is arbitrary. The hypotheses are internal ZF, omega and AD, a positive countable ordinal a, any ladder and tower on it, any ordinal theta and a set of rules with nonempty targets. Everything uses the same universe V.

The first alternative counts the distinct T in rules whose allowed segment has no maximum. The second asks for countable theta and well-orderable R. The audit expands both alternatives to the actual internal embeddings, including the existential quantifier over rules in the first case.

The conclusion gives one legal family K before quantifying over all U, including the empty observation. Each residual is attained by an admissible vector and is least in the internal ordinal order. For each class separately there is an internal embedding into its residual quotient. Legal includes the restricted quotient injection required by every rule.

## Proof and dependencies

The archived IU4103.targetOfTowerInputs consumes two properties of every given tower. IU4102.Native.towerRowMono gives the first. From IU4102.Native.allHeightDiagram the proof extracts the exhibited ladder, tower, presentation, prefix geometry and attainment. IU4102.Native.transportPrefixGeometry transfers the geometry to the original arbitrary ladder and tower, providing the second property. No implication from Simultaneous and no CutPullback is used. Neither is established here.

The checked optimization, cap recursion, internal determinacy argument and fixed-vector upper are the existing public receiver's own dependencies. Previous separate work on explicit supremum tables and uniform prefix programs is unchanged and unnecessary for this join.

Every public source is pinned to shalunov/math commit 6ca8f03c7d6d1a5c6237d06a8bfb3997824801bb. The 321 paths and Git blobs in imports.tsv also match main 11687962002427eba393b5a2fcc6b0c7e17d8958 at inspection. The 310 object digests for the all-height provider agree with the published SOURCE-DELIVERY.tsv (Git blob 138b2cb0ab760eb098dbb78148496e50e9ae867a) in invariants-and-universality/lean/preserved-codex/4102-all-height-geometry. The remaining eleven public inputs belong to the existing ordinal receiver. Source IU4102.lean has SHA-256 a85012e73828479b19f44b5d47f043a1c5eb90c3e3262c5cfc68e53e7e1c01c3.

## Evidence

Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc) with stock Init. The project Mathlib pin is 56a005855ea17e0b0958f73ec801ae140b0a1679. The closure needs no Mathlib imports.

* imports.tsv is the complete public import order with sizes and both source digests. objects.tsv records actual object hashes. The existing 78 input objects were reused and only 243 missing public import objects compiled. logs/prerequisites.log records that preparation.
* RESULTS.tsv binds the two new sources and objects to their original strict compiler and independently named stock kernel receipts. The silent successful strict log for the theorem is zero bytes. logs/run.log gives the original commands and statuses.
* The audit source checks definitional compatibility with the prior target and separately with the expanded alternatives and costs. logs/IU4103SimultaneousAttainmentAudit.strict.log contains the telescopes and axiom output. Fresh.lean and logs/fresh.log give the separate strict import and independent axiom report. Only propext, Classical.choice and Quot.sound occur.
* SHA256SUMS verifies the checkpoint. The compiler and kernel receipts cover only the new join and its audit. All earlier proof sources and receipts were retained unchanged. In a clean verification directory with the public objects from imports.tsv available in obj, check.sh gives the exact check procedure. Keep the original receipt files separate from any future checks.
