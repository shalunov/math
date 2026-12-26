# Verification of 17.2.1 and 17.2.2

Both complete printed results were verified on December 26, 2026, using their original, unchanged Lean sources. No proof source was added or modified.

| Printed result | Existing Lean declaration | Checked scope |
| --- | --- | --- |
| [17.2.1 (`uni:val:root`)](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3946-L3959) | [`IU.Root.full_root_calculation`](PairedRootSolution.lean#L9-L20) | The exact rooted product cofinality and both unrooted losses for connected radius-two guests, with every positive uniform subdivision and lower bounds against arbitrary hosts of the original size bound. |
| [17.2.2 (`uni:val:diagonal`)](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3990-L3994) | [`IU.Root.valency_diagonal`](Solution.lean#L10-L19) | Cofinal failure gives the strict product bound. At every singular cardinal, one valency-preserving host forces eventual ordinary single-host universality. The proof also gives the root-loss bound for each covering budget. |

The literal single internal host specialization of the second result is [`IU.Root.eventual_of_one_internal_host`](ValencyDiagonal.lean#L58-L66).

## Original source-bound checks

| Result | Project modules / Mathlib roots | Strict target compilation | Named `leanchecker` | Fresh kernel replay |
| --- | ---: | ---: | ---: | ---: |
| 17.2.1 | 36 / 14 | 0 | 0 | 0 |
| 17.2.2 | 40 / 15 | 0 | 0 | 0 |

The two named targets compiled with `--trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`. Both named compiler runs, both named module replays, and both fresh kernel replays had empty standard error. Each named axiom audit reported exactly `propext`, `Classical.choice`, and `Quot.sound`. The other module named `Solution` was excluded.

The unchanged shared dependency [`SubdivisionGirthUpper.lean`](SubdivisionGirthUpper.lean) has two existing `unnecessarySimpa` style warnings at lines 104 and 111. Its extra warnings-as-errors attempt exited 1; the ordinary repository compilation with `--trust=0 -j1` exited 0. The strict results in the table refer to the two named endpoints, not every dependency.

Lean 4.35.0; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The targets were checked at [public revision `dc8b61e4`](https://github.com/shalunov/math/tree/dc8b61e4a502b31bae6dcccb1d2e40b604fe86fd/invariants-and-universality/lean/sparse); the same source bytes are on main.

| Source | Bytes | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| [PairedRootSolution.lean](PairedRootSolution.lean) | 556 | `9f02bdd7a4e49dab8d95af1b36a862e858ba3813` | `65527f9b9c4074f6b0a01aa1050ee50edcfa981ad687b2b92d7797d7fefec099` |
| [Solution.lean](Solution.lean) | 687 | `383ef9b1d5b4aa3d8be23dc279f2f0e169be03da` | `163621ddab03b4325afd40dff72fd2f8f5b23a520203a983ed812d7fdbd1c5c3` |

| Result | Original import manifest SHA-256 | Original receipt SHA-256 |
| --- | --- | --- |
| 17.2.1 | `869172479a24d92720227980a65c5b212e65e46ba7ab8d11fab28b917784f261` | `5c714598ce52d665d7cebb64e2863fea7be6ec9659e11c19172a5114cdc9d927` |
| 17.2.2 | `b47a0cdcd938d47c6d24580be2beee6ac4b802b58e5b7b8d79f4eb174c3f874f` | `374e020b5a22ad779cccf7e0f574bebdf2d7deba94dcc74d273abd9b28134ce2` |

This note records the original verification; it does not distribute build objects.
