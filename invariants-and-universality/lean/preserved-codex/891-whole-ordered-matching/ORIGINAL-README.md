# Theorem 8.9.1 · Ordered matching

The terminal declaration is `IU891.Ordered.printed_ordered_matching_8_9_1` in `src/IU891OrderedMatching.lean`. Its type is `∀ M : IU823FO.Model, IU891.Ordered.OrderedMatching M`. The only hypothesis inside the original statement is the model's own AD. The audit checks the equivalent expanded type and prints the defining fields.

## Statement and proof

In shalunov/math at `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`, the source is `invariants-and-universality/Source/InvariantChoice.tex`, Git blob `2cc034353cd9a50c6549fd7924becdadce71f143`. The literal label is `inv:t:mixed`. The setup begins at line 1326, the statement occupies lines 1369–1378 and the proof occupies lines 1454–1503.

For each two normalized words, the target reduces to the source exactly when assignments of the printed kind exist. The words have internally finite length with alternating block tags. A nonempty random block has an internally finite list or a list indexed by the model's full omega. The realization is an internal map on the original tuple spaces with the specified pushforward on all internal target events. Matching assigns distinct source sites to the target random sites and requires the Turing base at each source site to be below the base at its target. Every target category block is assigned a source category block. Both possible strict orders of each opposite-type pair must be preserved.

* The existing conditional assembly is `IU891.Ordered.ordered_matching_of_no_failureCode`, Git blob `76a248e15b49fac825036ab806b4a95325d7c7e3`, commit `4d3418afcdedde0bde5ea40c396ef0a2caff0896`. Its sufficiency proof supplies the internal forward map. Its necessity proof eliminates the two wrong final block types and the missing small test. Failure to compute a row gives the original failure code.
* The argument filling that last input is `IU881.Freeze.no_failureCode M`, in `881-whole-martin-outer/seal/src/IU881MartinOuter.lean` at `a85fb33337f60614bc3a2d5ea1caaa3f3f80f776`, Git blob `6566bacaee213ee406b9afed7975ec3596b63e04`. It rules out the same failure code under AD on the very same model. The terminal declaration needs no extra assumption.

## Checks and source order

All paths in the evidence files are relative to the indicated repository revision or this package. SHA-256 digests refer to the original bytes. Git blobs are ordinary Git object IDs.

* `pins/` gives the print and toolchain marks and Lake pins. The checks used stock Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
* `evidence/module-order.tsv` gives the actual transitive import order, including Lean, Mathlib and its packages. Direct imports come from Lean objects with repeated names coalesced. `evidence/import-order.tsv` pins each of the 1,145 project providers to shalunov/math and identifies its build status. The original assembly and 764 project dependencies were reused. Only 380 missing public dependencies were built for import, with source and object hashes checked against the original pins. The retained IU823Scope option is confined to that older provider.
* `evidence/donor-import-order.tsv` maps the 945 project providers in the §8.8.1 production closure, including the 565 providers shared with the installed assembly. It points to the original published receipts for the new modules of that release and its block-comparison predecessor. There was no separate kernel replay of the donor.
* `receipts/coimport-final.strict` checks the type of the exclusion and its application to the assembly. `evidence/source-order.tsv` identifies the two new files, compiler objects and corresponding receipt hashes. Each module has its own `.strict` compiler log and independent `.kernel` named replay. The compiler used `--trust=0 -DwarningAsError=true`.
* `receipts/IU891OrderedMatchingAudit.strict` prints the final declaration, the expanded equivalence, the original word and matching fields and the full transitive axiom list. `evidence/axioms.tsv` records that list. `evidence/constant-uses.txt` reports transitive constant reachability from the final theorem. The proof depends only on `propext`, `Classical.choice` and `Quot.sound`.

The two new Lean files are the only proof sources bundled here. To verify the package bytes, run `sha256sum --check SHA256SUMS` in the extracted directory.
