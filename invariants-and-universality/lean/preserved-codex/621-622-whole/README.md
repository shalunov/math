# Invariants and Universality · §§6.2.1 and 6.2.2

Import **IUChapterSixJoins**. The only new mathematical source is [src/IUChapterSixJoins.lean](src/IUChapterSixJoins.lean). The other four Lean files check the imports, signatures, proof terms and axioms. The order file gives an immutable public source for each predecessor. The module is a delta against those sources.

## The two endpoints

**[§6.2.1](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Choice-on-Quotients.tex#L97-L123)** · `quot:thm:qsum`

`IU621.printed_qsum_6_2_1` uses the formula for AD⁺ in the given ZF membership structure. Its set parameters have the exact predicates from the published receiver. `IU621.qsum_for_rows_6_2_1` forms the quotient, family, tagged total, product and every restriction starting with the rows alone. `Rows` includes the internal ordinal, the one sequence of relations and the class size bound.

The four equivalences have the row classification condition on their left. Their right sides are the exclusion of an injection of Q into the untagged union S, one selector on S, the first-coordinate-preserving bijection for every nonempty perfect restriction, and the injection of D into the product with unrestricted tags. The wellorders are indexed by S. In the negative case the result gives one row receiving Q. The proof supplies `IU611.hcForward_6_1_1` to `IU621.qsum_reduction` after applying the model's own `IU611.F.adPlusH`.

**[§6.2.2](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Choice-on-Quotients.tex#L150-L164)** · `quot:cor:qomit`

`IU622.printed_qomit_6_2_2` proves the entire previously defined proposition `IU622Bind.printed_qomit_6_2_2`. The new theorem `IU622Bind.hcProvider_6_1_1` supplies its provider for every structure and original ZF instance using the same internal AD⁺ equivalence. There is no outstanding provider hypothesis.

Ordinary internal AD suffices for the disjoint Cantor sets in each mode and for the joint witnesses. The family index is an arbitrary internal ordinal. The tuple quantifier includes zero and repeated entries. Avoidance uses HC transitive closure or the tagged output class with its tag ignored. The Y restriction is exactly the tagged family meeting K. The final implications on the very same witnesses have AD⁺ and any of the five conditions as antecedents. X has the size of D and Y has the size of D when κ is nonzero.

## Provenance and receipts

The manuscript Git blob is `63ec319ed6295e03f9e68cec7e45691162bf90e3`. The three predecessor releases are

* [IU611WholeQHC](https://github.com/shalunov/math/blob/3e27119cf0d850829a925f4b9bd93bc172bd99d7/invariants-and-universality/lean/preserved-codex/611-whole-hereditarily-countable/IU611WholeQHC.lean)
* [Binding621](https://github.com/shalunov/math/blob/18a3bf3ad3ea8b163798434383097d4041d85dd4/invariants-and-universality/lean/preserved-codex/621-internal-implications/src/Binding621.lean)
* [QOEndpoint](https://github.com/shalunov/math/blob/595564479c6a4409d95ba8f7d9cead5e7339da39/invariants-and-universality/lean/preserved-codex/622-conditional-common-omission/src/QOEndpoint.lean)

`source-order.tsv` combines the public orders in `pins/` and provides one source path, revision, Git blob, SHA-256 and original object hash per module. The two 622 order parts concatenate byte for byte. The 124 modules from §6.2.1 are embedded in the 201 retained modules from §6.2.2. All 54 overlaps with §6.1.1 matched before the co-import. The 228 missing objects were built from their exact sources in the original order. Standalone upstream audits are outside the dependency graph. See `receipts/overlap.tsv` and `receipts/import-objects.ndjson`.

The original endpoint runs are in `receipts/checks/`. The compiler ran with Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, trust zero, a single thread, warnings as errors and both implicit options false. The Mathlib checkout was `56a005855ea17e0b0958f73ec801ae140b0a1679`. The import graph uses stock Lean and the listed modules.

* `Coimport6.log` shows the actual loaded upstream signatures.
* `bindings.tsv` records exact new source and object hashes in order. `runs.ndjson` captures commands, exits, stdout, stderr and fresh stdin.
* `stock-kernel.log` covers the new module. `named-kernel.log` checks the proof constants and resubmits each declaration under a fresh name to the Lean kernel.
* `fresh-import.log` includes the named endpoints and expanded definitions. `axioms.log` is the separate imported axiom audit.

Verify the files with `sha256sum -c SHA256SUMS`. To check the new work alone, use `python3 check.py PINNED_OBJECT_DIRECTORY MATHLIB_DIRECTORY FRESH_OUTPUT` with the stock binaries on PATH. The first directory should contain exactly the listed 429 flat predecessor objects. The script verifies their bytes before and after checking the new files.
