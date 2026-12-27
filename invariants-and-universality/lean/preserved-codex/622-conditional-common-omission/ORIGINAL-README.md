# §6.2.2 · A common omitted family

**Status**  The ordinary AD result and the transport of the five conditions have been checked. The full implication under AD⁺ still requires the §6.1.1 provider. This package gives no unconditional proof of the whole corollary.

[Printed statement and proof, lines 150–185](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Choice-on-Quotients.tex#L150-L185) · `quot:cor:qomit` · TeX Git blob `63ec319ed6295e03f9e68cec7e45691162bf90e3`.

## Entry points

All new names below are in `IU622Bind`. Import `QOEndpoint`. The source of that module and the beginning and end of `receipts/fresh-import.txt` show the target and checked theorem types.

* `printed_qomit_6_2_2` is a **proposition** quantifying over arbitrary `IU823FO.Model`. `Printed622` includes the assertion for each mode separately and the joint assertion for two families with the same rows and relation sequence. The two family index ordinals can differ.
* `qomit_joint_verified` and `qomit_single_verified` require ordinary internal AD alone. They also give the full size conclusions for the same pair under any of (iii), (iv), (v). They consume `IU622Join.qomit_joint_moving` and `IU622Join.qomit_moving`. The latter supplies the empty opposite family.
* `qomit_joint_conditional` takes the local forward implication on an interpreted model. `printed_qomit_6_2_2_of_hcForward` proves `HCProvider → printed_qomit_6_2_2`. Only (i) and (ii) still need the provider to obtain full sizes. No provider is asserted or added as a Lean axiom.

The independent §6.1.1 dependency is exactly

```lean
∀ (M : IU16410.Sets.{u}) [IU611.ZF M],
  IU16410.Formula.holds M.mem (IU611.F.params M) IU611.F.positiveDeterminacy →
    IU621.HCForward M
```

Here `IU621.HCForward M` quantifies over the internal Cantor domain, E₀ quotient and arbitrary subfamily of HC, taking no injection from the quotient into that family to the simultaneous wellordering conclusion. It is defined in the pinned `Binding621`. The supplied-decoder cases do not fill that telescope.

## Clause audit

* `IU622.Data` uses the original ordinal κ, one relation sequence, at most countable classes, an ordinal δ indexing the maps and all internal finite tuples, including empty and repeated tuples. All graphs belong to the given membership structure. The original `IU622F.Omission` contains disjoint Cantor copies and the exact two restrictions X and Y. Its `Miss` and `Hits` clauses use the transitive closure on HC outputs and membership of the class in a tagged output, ignoring the tag. `meeting` identifies Y with precisely those elements of D whose class meets K. Neither X nor Y changes in the conditional size conclusions.
* `QOMap` and `QOTags` construct graph inverses, powerset images, restrictions, product and tagged lifts. `QORows` uses `IU621.ZF.binaryBridge` and `IU621.Recipient.pullSequence`. Separation trims the pullback to the actual square. `Conj.rows` transfers equivalence and countability. `Conj.point`, `row_class` and `inverse_class` give class readback in both directions.
* `QOClasses` uses the same class image function across every row. The total untagged family is an extensional union. Equal classes retain a single selector value. The row and family isomorphisms, together with `IU621.equinumQuotient`, transport (i), (ii) and (iii) by composition of internal graphs. No simultaneous family of row classifiers is chosen.
* `QODomains` gives forward and inverse maps with the original tag on every restriction, including the total. `QOPerfect` uses `IU621.Recipient.supportAgree` at all internal prefix lengths for closedness and absence of isolated points. `Conj.perfect_iff` uses the whole image and its exact preimage. `Conj.all_iff` transports every tagged bijection condition in (iv). `Conj.moving_iff` allows the injection in (v) to move tags.
* `QOEquivalent` applies `IU621.qsum_reduction` to one support sequence with the exact inputs from `IU621.ZF.inputs`. `four_iff_moving` includes all four other graph tests. `AnyCondition` is the disjunction of all five tests. `Positive` is the literal internal positive-determinacy formula. `Sizes` asks for X equinumerous with D and, for κ distinct from the empty ordinal, Y equinumerous with D.
* `QOExpansion` interprets the unconstrained ω₁ symbol of the ordinary model by internal Separation, Foundation and Replacement on relations on ω. `Expansion.data` keeps every actual field of the original data. The universe, membership, natural lengths, application and maps are unchanged. `QOBinding` checks the five tests across this interpretation, uses the checked selector injection for the direct branch and supplies `selector_sizes` via `IU621.Recipient.transfer`. No interpretation assumption on the original ω₁ field enters the printed target.

## Source order and checks

The public revision is [a34145666cef5b56590ce3b9cddf1670a8c93d27](https://github.com/shalunov/math/tree/a34145666cef5b56590ce3b9cddf1670a8c93d27/invariants-and-universality/lean/preserved-codex). The 191 files in `public/` are the full non-stock import closure. The 10 new proof modules and three audit modules are in `src/`. The TSV contains the immutable repository paths, Git blobs, SHA-256 hashes and direct imports in order. Its two ordinal columns preserve the original relative orders of both source lists. The standalone upstream audit modules are outside this closure.

The two original ordering records in `provenance/` are the §6.2.1 manifest (Git `028e454f16d422a7b1890f2c627875fb00ab7541`) and the §6.2.2 source pins (Git `ab9497ef069209df9d51c6aac7ab6c0093be8b9c`). All 124 existing dependency objects were matched by source and object hashes, including the 47 shared modules. The additional 67 public files were compiled in the supplied order and matched the original object hashes. Their raw runs are in `provenance/public.ndjson`.

The root `manifest.json` binds the order, dependencies, sources, checker and 61 named proofs. `receipts/original.json` binds the manifest and original strict runs, command arguments, exit codes, raw outputs, object hashes, tool hashes and axiom lists. Each new proof module passed stock `leanchecker --verbose`. Three separate fresh imports check telescopes, re-submit every named proof under a fresh name to the stock kernel, and report axioms. The separate text outputs are in `receipts/`. Only `propext`, `Classical.choice` and `Quot.sound` occur in the named audits. External proof-level choice does not supply internal choice functions.

The original run used Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` on x86-64 Linux with one thread, trust zero, warnings as errors and both implicit settings false. The Mathlib checkout was `56a005855ea17e0b0958f73ec801ae140b0a1679`. No Mathlib module is imported. Stock Lean resolves the remaining imports.

From this directory with the matching tools on PATH, verify the package with `sha256sum -c SHA256SUMS`. An independent reviewer can run `MATHLIB_DIR=/path/to/mathlib python3 verify.py /new/output /directory/of/pinned/objects` with one or more flat dependency object directories. Omitting those directories invokes the source build mode. The original run used the matched objects. Keep the new output path outside the package.
