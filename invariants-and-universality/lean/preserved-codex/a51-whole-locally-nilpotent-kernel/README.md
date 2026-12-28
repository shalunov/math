# A.5.1: Locally nilpotent kernels

[`Weiss.locally_nilpotent_by_fg_nilpotent`](Lean/LocallyNilpotentKernel.lean#L25) formalizes the [numbered result](../../../Source/edition-xi-ordered-rounding.tex). Every Borel action of a countable group with a locally nilpotent kernel and finitely generated nilpotent quotient has a pointwise increasing exhaustion of its orbit relation by finite Borel equivalence relations. Arbitrary stabilizers are allowed.

The proof uses a sufficient finite coordinate bound. It does not formalize the sharper auxiliary Hirsch-length count or iterated-log radius estimate from the written proof. Neither is a hypothesis or conclusion of the numbered theorem.

## Verification and replay

The checked export was accepted by six kernel checkers; the endpoint uses only the three standard axioms. See [verification](receipts/verification.tsv) and the [exact source order](receipts/source-order.tsv). The latter lists all 57 production modules. 8 are reused at immutable public revisions; a dot marks this checkout.

Use stock Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` with the monograph’s Lake lock. Load the listed sources in order, checking the input digests. Compile with `lean --trust=0 -DautoImplicit=false -DwarningAsError=true` into an output directory first on `LEAN_PATH`, preserving the listed module names (use slashes for dotted names). Run `leanchecker -v LocallyNilpotentKernel` against those objects. No compiled objects are included here.

Existing BorelProof attribution and its upstream Apache 2.0 license are preserved.
