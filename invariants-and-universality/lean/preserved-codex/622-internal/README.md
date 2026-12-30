# Well-ordered aggregation in internal ZF models (§6.2.2)

[Printed proof](https://github.com/shalunov/math/blob/60a40481d464209a380fbf29c9d0bfeb2e46e970/invariants-and-universality/Source/Choice-on-Quotients.tex#L163-L195) · [Checked aggregate](IU622OrderedAggregate.lean#L18) · [Original verification](receipts.json)

The checked construction makes one internally coded ordered table of all finite arities with countable last sections, gives finite witnesses using internal induction, characterizes all tagged restrictions via the same table, and splits an already supplied internal continuous Cantor injection into two copies. The result is interpreted with actual model graphs and Separation/Replacement, not externally standard natural numbers.

This scoped result does not prove §6.1.1's internal meager unions, simultaneous internal AD/Mycielski or §6.2.1's exact tag-preserving equivalence. It does not close the printed corollary or change the numbered coverage count.

The original source and [source-bound compiler/checker receipt](receipts.json) give 32 successful invocations, including independent fresh replay of the aggregate and 98 axiom-checked theorems. The only project dependency is the exact existing [CohenModel](../16410-scoped/CohenModel.lean), Git `cb3a1ef6538eeb0a4e4013d41cacaff9e6c59fd9`, with stock Lean 4.35.0. The exact 45,451-byte archive passed all 18 member checksums (SHA-256 `4effaf399d6fd1f2a4dd166e3c207a3ffda6f1aab0bb19efd47bbfec464a8e8e`). Every included Lean proof source is unchanged.
