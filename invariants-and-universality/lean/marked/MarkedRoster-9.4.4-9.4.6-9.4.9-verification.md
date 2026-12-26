# Verification of 9.4.4, 9.4.6, and 9.4.9

The original Lean proofs were checked again on December 26, 2026, without source changes. These are three complete numbered results, not new proofs or a hosted verification.

| Printed statement | Existing Lean declaration | Scope |
| --- | --- | --- |
| [9.4.4 (`mr:fresh`)](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/marked-roster.tex#L97-L99) | [`InvariantsUniversality.FreshMarked.marked_head_not_epi_on_nonmeagre`](MarkedFinal.lean#L2763-L2777) | No reduction to EΠ on any nonmeager Borel restriction of the literal marked head relation, with no invariance assumption. |
| [9.4.6 (`mr:shani-pcpstar`)](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/marked-roster.tex#L192-L195) | [`InvariantsUniversality.MarkedRank.literal_PCPStar_not_epi`](MarkedRank.lean#L146-L157) | A Borel PCP* relation on a literal restriction of a countable product, with countable raw class projections and no reduction to EΠ. |
| [9.4.9 (`mr:kz-fibres`)](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/marked-roster.tex#L236-L241) | [`InvariantsUniversality.FreshMarked.marked_counterexample_over_EThree`](MarkedFinal.lean#L2802-L2814) | One Borel graph and equivalence relation refining E₃ base comparison, with exact E₀ degree on each nonempty whole-class fiber and no reduction to E₃ × E₀. |

## Source-bound checks

An isolated 47-module dependency closure compiled once. Both target modules compiled with `lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` and passed named `leanchecker --verbose` replay (exit 0). Separate `#print axioms` checks for all three declarations reported exactly `propext`, `Classical.choice`, and `Quot.sound`. A combined proof export contained all three declarations and passed a separate stock `leanchecker --from-export` check (exit 0; “Lean default kernel accepts the solution”). Export SHA-256: `e7337f9a6b3f5cd071e3313797c846aab11728873ed673821db646e245c0ca02`. This note records the verification; it does not distribute the export or build objects.

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The check used the Lean sources at [public commit `dc8b61e4`](https://github.com/shalunov/math/tree/dc8b61e4a502b31bae6dcccb1d2e40b604fe86fd/invariants-and-universality/lean/marked). Their Git blobs and SHA-256 digests match the unchanged files on main.

| Lean source | Bytes | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| [MarkedFinal.lean](MarkedFinal.lean) | 149,578 | `f0717692bd4dd4eed8acdeeb7b66ed41d687ce0f` | `f9527835cb5d7e8ee9c4a6c6469d5dd5064f5b886251b5c01c217d82dcab8d6f` |
| [MarkedRank.lean](MarkedRank.lean) | 16,126 | `4431b23c9681106fa35d67dcec2bfd475eca5c81` | `f2c27f1f94201f86870c15c0bd9b113593e23706a7adc10c56740e4943994fd6` |
