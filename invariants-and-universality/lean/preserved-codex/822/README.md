# Diagonal evaluation (§8.2.2)

[Printed statement and proof](../../../Source/InvariantChoice.tex#L179-L203) · [Exact final theorem](IU822FairWhole.lean#L13-L30) · [Internal fair-coin probability](IU822FairExistence.lean#L14-L46)

`IU822Internal.printed_diagonal_evaluation_8_2_2_internal_with_fair_coin` proves the original diagonal comparison in arbitrary pure-membership models of ZF and internal AD. The fair law is constructed in the model before the set A is chosen. For each typed A, a single internal H is exactly the cone test. There are separate witnesses for the constructed fair law, every prescribed internal Borel probability (including laws with atoms), and category. Every comparison is for all internal degrees above the actual join. The [sentence endpoint](IU822FairWhole.lean#L32-L35) also proves semantic entailment for the literal first-order formula.

This does not presume transitivity, external standardness or countability of the model, an external probability law, or the existence of a model. The checked fair law is a normalized countably additive internal graph on the least cylinder sigma-algebra with the exact fair masses for every internal cylinder. No later theorem is counted by this release.

## Preserved source and original checks

[Source order](source-order.tsv) selects the 65 unchanged base proof modules and 18 fair-law proof modules. They depend only on `Mathlib.ModelTheory.Definability`, Git blob `1d24d4571dc827a98380c5bb622d9f96fa53f60e` at Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The toolchain is Lean 4.35.0, `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The extra Lean files are verification clients, not proof dependencies.

The original [base manifest](receipts/manifest.json) binds all 65 original sources and compiled objects, with [fresh kernel](receipts/kernel-fresh.txt) and named/export success. The exact base archive, SHA-256 `a6620f3017718ea9d684f3651d645cea63f66248764cb8751875044afd58f4d2`, passed all 145 member checksums.

The original [fair-law manifest](fair-receipts/manifest.json) binds all 18 added sources, separate compiler/kernel exits, and the exact retained objects. The [expanded theorem and axioms](fair-receipts/literal-type-and-axioms.txt), [axiom report](fair-receipts/declarations.tsv) and [separate stock named replay](fair-receipts/kernel-named.txt) cover 361 added declarations and four named endpoints, without replaying the retained proof. Only `propext`, `Classical.choice`, and `Quot.sound` are reported. The named replay transcript only removes the original local directory prefix; original SHA-256 `507f7655d61cec913f5aded9adb29eb8bb6e98c8b1e12dd04e09d7ad83b7b012`. The original fair-law archive, SHA-256 `414b474e153e14e1714b7a27264330bab5f5033c39c92b09cf3f47b606d07ad2`, passed all 71 member checksums. The unpublished environment-inventory transcript has SHA-256 `eb461876e1894d3e46e263e3b04eac03c59607ba7c978e33131e7f4bfad21f31`. No binary or machine-local inventory is included.
