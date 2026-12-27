# Bounded relative class membership at one elementary cut

The only new source is src/IUActualRelativePredicateClass.lean.
Its direct import IUActualRelativePredicateHistory has Git blob
fa02884899a645e38a0f941d9544b21b97b8eb8d at shalunov/math commit
11cd87e904fa6bb0fc6bb03a235f9206fd6d0648 under
invariants-and-universality/lean/preserved-codex/13b3-relative-predicate-history/src/.
The public blob was checked at that path. The ordered manifest records
the source and object identities and public origins of 21 unchanged
providers, followed by the new module.

## Setting

The application concerns the two marked tracks in
Geometry-of-Measure-Extensions.tex lines 3582–3590, Git blob
da972ca469bce352e9ab5ee6363e88fdb1e833f6. The namespace is
IU.CardinalFoundation.Relative.Internal. The original World supplies
LevelObservation, inaccessibility, the printed goodness hypothesis for
predicates contained in the initial ordinal and a bound on W.A below it.
The upper domain is W.X = W.level W.A W.κ.ord. Its unary predicate is W.A.

## Results

* stageValueFor at [z,a,P] asks for the actual pair (a,z) satisfying
  terminalFor. stageMemberFor at [y,a,P] requires y in such a value z.
  classFor at [y,P] quantifies the ordinal index. World.classFor_iff and
  World.classFor_subset identify the upper class with W.level P.val W.κ.ord
  for every P in W.X. No internal history of length κ.ord is used.
* For i below κ.ord, suppose Y = W.level C i is elementary with predicate
  C into W.X with predicate W.A. World.cut_isSuccLimit reflects the empty
  set and ordinal successors. World.lower_value_mem reflects each bounded
  stage value for P in Y. World.lower_stageMemberFor, World.lower_classFor
  and World.lower_classFor_subset give exact lower membership and inclusion.
  No goodness or inaccessibility assumption is imposed on Y.
* In the packed application, decodedClassFor takes only y. World.decoded_at_cut
  reflects the entire unique five-entry tuple and identifies its inclusion
  with the upper tuple. Its last entry is the unmarked A. Both the width
  and marker are strictly below i.
* World.decodedClassFor_cut specializes C to W.A ∩ i.toZFSet. It provides
  A in Y, both interpretations of the same unary formula, and the equality
  W.level A W.κ.ord ∩ Y = W.level A i.

This is a class membership result at a supplied elementary cut. General
elementarity between the interpreted structures, tail transfer, full
unbounded class identification, forcing and sharps remain outside scope.

## Verification

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The scripts record the original environment. Only the new module was
compiled and replayed. Strict Lean, native compilation, independent named
kernel replay and audit all exited zero. The audit checks 25 declarations
and prints all 21 theorem proofs. Its axiom union is propext,
Classical.choice and Quot.sound. SHA256SUMS includes the identities of
four generated outputs retained in the worker. ARCHIVE-SHA256SUMS covers
all other ZIP members. Prior sources, compiled files and caches are omitted.
