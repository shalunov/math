# Verified original receipt excerpt

Original strict compiler and named kernel command forms (same source/object bindings throughout):

```text
lean -j2 -DwarningAsError=true -DautoImplicit=false -o MODULE.olean MODULE.lean
leanchecker -v MODULE
```

| Module | Strict/kernel/PASS lines in the original receipt | Original object SHA-256 |
|---|---|---|
| GraphChart | 61–66 | `5503882bffe14cf270e16578459d59f1fa0fa7bf312443ef41b35db90bf65e83` |
| GraphMatch | 100–105 | `0541e4027df6fc7354d76ca43a67fd44830915ba163ce1e6403a24d820ed1d9f` |
| Residual | 94–99 | `c229c80cf015af415fada4e707ec44adf6361020a61f0af18d69dbb86869bd92` |
| GraphCoupling | 125–130 | `bf7bbd0fdc62af2894db495091c1fcb256f55b345ab86d80e158e9e805a570ec` |
| BorelCharts | 106–111 | `6c609e91dbace43d7e025ecb7c55ff9411872850c0c401cc9e2a061c2b3c7d2a` |
| DegreeCharts | 131–136 | `144ec041bc1fa9a35b83671124e76e59513a3954e7bde5b99b80e7d4f279f3a9` |
| ProductCoupling | 67–75 | `1b8bc53bf1807d3304ae313d1b8d2728553fc7846e35661ac956e1896d3dfe88` |

```text
'RNC.Chart' does not depend on any axioms
'RNC.common_part' depends on axioms: [propext, Classical.choice, Quot.sound]
'RNC.Chart.pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RNC.match_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'RNC.Chart.measurable_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'RNC.residual_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RNC.accumulate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RNC.graph_coupling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RNC.borel_charts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RNC.degree_charts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RNC.product_coupling' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Original archive SHA-256 `1cc1f634f2ea9e3e1d0f269303dc8dfab0ed994e1509a639361e6f5981ad2664`; complete original replay log SHA-256 `5136a62bcaef8f2df171321b72758451199da08c0bbe3d3d0a0ea13d4d6bb7f4`; original input receipt SHA-256 `89bb0e84355a5fd4d331134b181cb1ce77a54a64d7a7073f588c608b2cc1a79e`. This is an authenticated excerpt, not a copy of the full replay log or a new verification run.
