# §8.9.1 ordered matching · The missing random row

The manuscript reference is shalunov/math at
6fcbf322f7427c66d562949b1380a8b2cf5c36c9,
invariants-and-universality/Source/InvariantChoice.tex, inv:t:mixed,
lines 1369–1378 and the random position argument at lines 1477–1482.

## Scope

IU891.Ordered.failureCode_of_noComputedInput takes an arbitrary
IU823FO.Model M, the original IU891.Ordered.Word values W and T,
and F in M.obj. Its two proof inputs are IU823FO.AD M and
IU891.Ordered.NoComputedInput W T F. Its conclusion is
IU881.Freeze.failureCode M. The exclusion of that obstruction and the
numbered equivalence remain separate.

## Proof

IU891LostInput defines the row computation event on the original
prefix. Its internal formula uses randSectionV, vectorV, belowD and
fairD. Word.tagged supplies the bound on the random position, so
Realizes is unnecessary. Word.random supplies the actual row list.
The proof leaves the witness's target-law clause unused.

Ultra.decide and the negated ComputesRow clause give avoidance of
each present row on a Big event. Absent rows are vacuous. The exact
IU862.Native.Iteration.countable_union_avoid and
IU862.Native.no_free_omega_of_ad combine all these events over the
model's own omega. Ultra.combine intersects this with the given
typed, diffuse event. Ultra.witness picks a single prefix there.
The actual Fair intersection and Freeze.realize exclude a fair
constant value, and Shift.index_nat accounts for every row. This gives
IU891.Ordered.lostRow_of_noComputedInput with the original
IU881.Shift.lostRow conclusion.

IU891FailureCode applies Freeze.lost_to_slice and Freeze.code_equiv.
IU891FailureAudit records all five signatures and transitive axioms.

## Reproducibility

The project pins stock Lean 4.35.0 and Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679. This closure uses stock Lean
and the model modules. The pinned project manifests are in pins/.

evidence/module-order.tsv gives the 2,581 modules in dependency order
from installed object headers. evidence/import-order.tsv binds each
of the 204 public providers to a repository revision, path, Git blob,
and source and object digests. The 198 retained providers were used
unchanged, including IU823Scope with its recorded linter option.
evidence/public-build.tsv records the six first builds from the pinned
public IU881Halves through IU881Obstacle sources. Their original
strict compiler and named kernel receipts are included.

evidence/source-order.tsv lists the two production sources and audit
with their hashes, imports and original receipt hashes. Every new build
uses --trust=0 -DwarningAsError=true and has a separate leanchecker -v
receipt in receipts/. coimport-rows.strict and coimport-obstacle.strict
record the typed dependencies. IU891FailureAudit.strict records the
exact endpoint including explicit universe and model parameters.
evidence/axioms.tsv lists the transitive axioms of each declaration.
evidence/constant-uses.txt gives selected dependency checks from a
recursive traversal of the final theorem. SHA256SUMS covers the
remaining archive members.
