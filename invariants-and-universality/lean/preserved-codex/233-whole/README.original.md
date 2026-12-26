# Theorem 2.3.3 — Collapse or avoidance

The checked endpoint in src/IU233.lean is
`InvariantsUniversality.Resampling.Collision.printed_collapse_or_avoidance_2_3_3`.

[Manuscript, Least-Supports.tex lines 735–765](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Least-Supports.tex#L735-L765)
gives the statement and proof. Lines 514–555 give the source, rank and nondegeneracy assumptions.

## Mathematical correspondence

* IU233Statement gives the original Bank X, an arbitrary Borel equivalence R on a standard Borel target, and a Borel observation f. Each competitor g is a Borel reduction of its own equivalence F into R, together with a Borel reduction of F to a countable product of equivalences of the required rank. Choosing these witnesses in the data loses no generality. Both index types allow empty and finite families. Trial.hit_iff identifies the projection with membership in the saturated image. Avoids excludes every witness for every competitor.
* IU233Analytic proves completion measurability of analytic sets by measurable envelopes of continuous images of prefixes. IU233Choice constructs the least viable child at every step, proves measurable evaluation and recovers the parameter using closures. Its selector is correct on every point of the projection and constant outside it.
* IU233Forward uses the genuine single-input category and probability zero-one theorems. It passes each actual product coordinate through category_criterion or probability_criterion, whose forward erasure uses NoProperExtension.all. A common original input gives the target class. The other case intersects countably many complements. The ambient R has no rank restriction.
* IU233Reduction chooses two distinct points in every original factor. For a reduction the chart pulls back the Borel relation to the ideal codes. The public realization at this Borel rank contradicts any almost-full class. Probability separation supplies nontriviality. This exclusion holds even before assuming the absence of a proper extension.
* IU233Converse uses the public realization of any proper extension. The target equivalence and rank come from fair_joint_identity. A one-coordinate identity competitor forces a collision everywhere. The full-mask test rules out collapse. The lifted target accommodates any ambient universe.
* IU233 combines the two readings and retains the ordinary inclusive alternative, its simultaneous form on one almost-full set, and the independent reduction exclusion. The endpoint has no selection or determinacy premise.

## Provenance and replay

All 126 public Lean sources in public/ come from shalunov/math at
`f99c01f8938a132a43e7a9442dfb7610dd11847d`.
The original [source order](https://github.com/shalunov/math/blob/f99c01f8938a132a43e7a9442dfb7610dd11847d/invariants-and-universality/lean/preserved-codex/231/source-order.tsv) is included unchanged. Use its lines 2–127 ending at IU231Criterion. Its final row, IU231ExactRange, is unnecessary and omitted from the provider build. The script checks each Git blob against this table. Only the seven proof modules in src/ and the separate audit are new Lean sources.

The external environment is stock Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, with Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. Supply a built checkout of that Mathlib revision including its Lake packages. From a fresh unpacked package run

```sh
bash replay.sh /absolute/path/to/mathlib4
```

The original run compiled the unchanged providers with trust zero, preserving five nonfatal upstream lint diagnostics. All seven new modules and the audit used trust zero, one thread, both implicit-variable options off, and warnings as errors. Each new proof module passed a distinct named stock leanchecker replay. Audit233 prints the expanded statement definitions and 25 axiom reports including the final theorem. Its only dependencies are propext, Classical.choice and Quot.sound.

Original transcripts are in receipts/. Each new module's receipts include source and compiled-object digests from the run. The bundle contains portable source files, not architecture-specific binaries. Replay writes fresh logs separately. SHA256SUMS covers all packaged files except itself.
