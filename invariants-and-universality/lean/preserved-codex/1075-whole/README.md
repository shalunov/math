# Stabilizers modulo an amenable kernel (§10.7.5)
 
The complete [checked theorem](src/IU1075Whole.lean), `IU1075.printed_10_7_5`, proves both cone-fiber directions for the actual physical Turing-equivalence homomorphism and the actual projected stabilizer. It also proves both directions of weak action universality for arbitrary countable groups and a surjective quotient with amenable kernel. The standard discrete right Følner condition expresses amenability. Countability is checked on the whole cone above one actual oracle. A Borel action of a countable discrete group is represented by its measurable action maps.

## Identity quotient (§10.7.6)

The separate [checked corollary](src/IU1075Identity.lean), `IU1075.identity_quotient`, says that a countable group is weakly action universal exactly when actual subgroup conjugacy is weakly universal. It uses the subgroup membership-coordinate Borel structure and counting homomorphism fibers on arbitrary countable Borel equivalence relations. It does not merely set both groups equal in the conclusion of the general theorem.

[Printed source](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/iu-viii-main-decoder.tex#L203-L314), Git blob `59e9425ed508f4fb50128c1a298659189488209e`. [Original proof description](README.original.md) gives the frozen source and property-(T) construction. The [source ownership order](ownership.tsv) binds 140 exact checked modules. All 47 included nonpublic Lean sources are published normally; 93 exact public providers are referenced by immutable repository paths instead of copied. The certificate source `IU1075Cert.lean` is intact, as are both theorem sources.

[Original strict check](receipts/strict.log) · [Separate named kernel check](receipts/kernel.log) · [39 exact axiom reports](receipts/module-audit.log) · [Exact expanded theorem statements](receipts/statements.log) · [Full archive disposition](ARCHIVE-MEMBER-CROSSWALK.tsv) · [Ordered long evidence parts](ORDERED-RECEIPT-PARTS.tsv).

Only standard axioms or fewer. The final full expanded trace and the original compiler/kernel/axiom and actual source bindings are preserved. The exact original hashes and public provenance identify the optional external matrix input and historical verbose term displays; the formal proof does not import those files. No compiled objects were published and the publisher did not rerun Lean.
