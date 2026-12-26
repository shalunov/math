# High targets, §4.8.2

[Printed proposition and proof](../../../Source/transfinite.tex#L2104-L2126) (source blob `fc454b516fbc30a9249f198e884834b05e649cd6`).
The whole endpoint is [`InvariantsUniversality.Chapter4.HighTargets.printed_high_targets_4_8_2`](src/IU482PrintedHighTargets.lean#L19-L20).
For every countable potential-rank bound, it gives a Borel equivalence relation outside that bound that is not essentially hyperfinite and prime to no equivalence relation with at least two classes. The harmonic summand and the ladder summand are explicitly incomparable. The theorem discharges the single assumption of the [earlier conditional assembly](../482-scoped/src/IU482HighTargets.lean#L38) by proving nonclassifiability of the actual harmonic relation, identified pointwise with the summability relation.

## Source selection

[Exact source selection](source-order.tsv): 274 distinct project module names, including seven sources in `src/`, six unchanged [conditional sources](../482-scoped/src/), six other unchanged public sources staged for the final proof, and 255 retained public providers. The [older 254-module harmonic order](../../verified/post-halfway-ideal-choice-order.tsv) and original `HostStructures` are unchanged. The four preserved harmonic modules and the final endpoint retain their original compiler-bound identities. The release selects the checked narrow `IU482JumpPrefix` and the checked classifier with its replacement import header. Do not load the original full `HostJump` or the older alternate classifier of the same logical name in this source selection. No proof source was regenerated at publication.

## Original verification

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [original 15-module build order](receipts/build-order.txt), [direct imports](receipts/added-direct-imports.tsv), and [selected records](receipts/source-object-records.tsv) identify the sources and objects actually checked. [Original run fields](receipts/runs-excerpt.tsv) record all 15 trust-zero strict compiles, 15 independent named stock kernel replays, and five other checks with exit zero. The source and object identity checks reused the 259 retained project modules unchanged; the original [summary](receipts/original-verification-summary.log) records 71 standard-axiom audit entries. No publication-time build is asserted.

The [original endpoint kernel stdout](receipts/IU482PrintedHighTargets.replay.stdout), [expanded theorem and axiom stdout](receipts/final.check.stdout), and [terminal axiom rows](receipts/terminal-axioms.tsv) are preserved exactly. The portable selection is derived from the pinned published source manifests and the stated original resolutions, not represented as the original full 5,070-entry native path log. The original root archive SHA-256 was `464912deaabeb85d84c213c8d6b3279270c49c8834e5c6c301352cbd36155e74`; only normal sources and original receipt text are published.
