# Products in arbitrary membership models

The complete statement is `IU631Arbitrary.printed_products_6_3_1` at line 59 of `IU631AProducts.lean`. Import `IU631AProducts`. Its Git blob is `53fd3009f4926737e2338d6ab8aec60eb4d8cf3d`. The fresh consumer checks the explicit telescope and prints the endpoint and its definitions.

The [setup and statement](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Choice-on-Quotients.tex#L205-L233), [ingredients](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Choice-on-Quotients.tex#L248-L334) and [proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Choice-on-Quotients.tex#L337-L375) are in Git blob `63ec319ed6295e03f9e68cec7e45691162bf90e3`.

## Scope

The universe is any `IU823FO.Model` satisfying its internal natural-game AD. The arity is an element of `IU823FO.N M`. All subsets, graphs, bijections and witnesses in the conclusion are model objects. The support real space is the power set of the model's omega. Its quotient consists of the actual eventual-equality classes used by §6.3.2. The comparison to the §6.3.3 graph quotient is the public internal support-to-graph bijection. Fullness requires an internal bijection.

For an infinite initial ordinal K and n ≥ 3, the theorem gives the ordered witness iff the single function in the printed criterion exists. That criterion also gives an unordered witness. H(B) explicitly requires an n-element subset containing a triple in one member of P. One window covers every n in the uncountable-cofinality and omega cases. The other case uses the given countable bounded interval partition at countable cofinality above omega, with n = 3. The corollary `products_omega` proves existence of the test and both witnesses outright at omega. The endpoint has no transitivity, standardness, regularity, thinning, or witness-producer hypothesis.

## Proof map

* Base, Three and Window connect injective graph tuples, internal n-sets and triples. They define the canonical ordinal enumeration and graph projections. Products proves the equivalence between the explicit H and the simpler interval condition under the printed cases.
* Pad, Record and Reverse use induction over the model's own naturals. Finite columns carry quotient representatives and a second real codes the arbitrary position function, including repetitions. Decoding recovers the whole ordered input. The reverse map returns the ordinal coordinate with a default.
* Keep and Mixed inject discarded tags into omega and retain a full family. The unchanged internal roster gives one omitted label and one simultaneous family of reductions via `IU631FO.native_mixed_subset`. The proof identifies the two support class definitions, obtains a full product subset and pads the resulting same-interval tags.
* Transport pulls an n-set back along an internal bijection and transports full hitting. The ternary directions use both checked open-window theorems. Section handles higher arities at uncountable cofinality. It reads the first three tags of the least enumeration, uses the fixed J on the corresponding coordinates and fills every other tag in a common rectangle. Tag projection is bijective on the constructed set.
* Bound, Thin and Omega port the priority construction to model-finite padding. For any fixed padding set, the scores of triples from that set plus two points are bounded by internal induction. The §6.3.2 row comparison makes the least bound constant on all distinct pairs of one full part. J can prescribe the desired color and encode that bound as a singleton real. The chosen triple is disjoint from the padding and is the unique highest-scoring triple of the resulting n-set. Thus the graph uses neither an enumeration of Q nor a choice of representatives. The checked omega-product bijection transports it. This argument does not require the separate silent-padding result.
* Products joins all branches. Neither the transitive endpoint nor its adapter is imported.

## Source order and checks

This is a delta. It contains exactly the 14 new proof modules, their fresh consumer, manifests, scripts and original receipts. No earlier Lean sources or object files are duplicated.

* `sources.tsv` orders all 181 modules by imports. For a 40-digit revision, the repository is shalunov/math and the path is relative to its root. For `preserved`, the path is relative to the earlier delivered §6.3.1 collection, SHA-256 `d1e09102977b0e78b5f79fbfcee24260502325537bd26e72bb6b2f001995ac27`. Those 28 roster files are unchanged. For `new`, use this directory.
* `receipts/closure.tsv` adds actual object digests. `receipts/imports.tsv` records the import environment before compilation. The 160 inherited source and object hashes match the earlier strict receipt, as listed in `receipts/preexisting.tsv`. The seven additional public source comparisons are in `receipts/public.tsv`. The remaining package dependencies are Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.
* `receipts/strict.log` binds commands and hashes. `receipts/kernel.log` lists the independently replayed modules. `receipts/fresh.log` includes the fresh endpoint, definitions and axiom reports. The 89 new theorems, 32 new definitions or abbreviations and 14 named donors use only standard axioms.
* Verify the extracted records without Lean by running `sha256sum -c SHA256SUMS` and `python3 audit.py`. The build script `verify.sh` records the original workspace layout and writes new logs when run. Use a separate working directory for any reproduction. In a matching Lean and Mathlib environment with the 167 checked imports on LEAN_PATH, the following commands verify only the new work.

```bash
set -euo pipefail
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD:$LEAN_PATH"
flags=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
mapfile -t mods <modules.txt
for m in "${mods[@]}"; do
  lean "${flags[@]}" -o "$m.olean" "$m.lean"
done
lean "${flags[@]}" CheckArbitrary.lean
leanchecker --verbose "${mods[@]}"
```
