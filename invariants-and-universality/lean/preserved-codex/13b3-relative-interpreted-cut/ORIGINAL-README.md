# Parameter-free relative interpretation at one elementary cut

The new module is src/IUActualRelativeInterpretedCut.lean. The sole direct
import IUActualRelativePredicateClass has blob
453646cbb2d0fa9709b4bedf0d1ceb252111fd01 at shalunov/math commit
b2f10801e8501e10b3ceee9792b30002679d6f7e under
invariants-and-universality/lean/preserved-codex/13b3-relative-predicate-class/src/.
The public file matches the retained source exactly. evidence/ordered.tsv
records all 22 unchanged providers in dependency order and the new module
last, with source paths, sizes, SHA-256, Git blobs and original object hashes.

## Scope

Geometry-of-Measure-Extensions.tex lines 3585–3590, Git blob
da972ca469bce352e9ab5ee6363e88fdb1e833f6. Everything below is in
IU.CardinalFoundation.Relative.Internal. The supplied World W has its
original LevelObservation, inaccessible cardinal, goodness and bounded
predicate assumptions. Write X = W.level W.A W.κ.ord, C = W.A ∩ i.toZFSet,
Y = W.level C i. Assume i < W.κ.ord, Elementary C Y W.A X, a marked pack
W.A = TwoTracks.pack E r γ A with r : d.ToType and A ⊆ γ.toZFSet.

* decodedPredicateFor binds all five track entries and checks membership
  in the last entry. World.decodedPredicateFor_iff and
  World.decodedPredicateFor_cut identify this unary test with membership
  in A on X and Y, using the checked uniqueness and reflection results.
* Interpretation.translateBounded exposes the current de Bruijn levels
  after the free variables. bindLast quantifies only the newest level and
  guards it with the unchanged decodedClassFor. translate removes the
  empty level context. Neither test adds parameters to the output.
* Interpretation.realize_translateBounded and realize_translate establish
  the semantic induction for the actual structureOn interpretations and
  literal inclusions. The proof works for empty carriers. It does not use
  an internal set of all elements of the interpreted domain.
* World.realize_at_cut supplies both inclusions and the realization
  equivalences at every free-variable type. World.interpretedCut applies
  the given elementary inclusion to that same translated formula. It proves
  Elementary A (W.level A i) A (W.level A W.κ.ord).

No tail transfer, arbitrary unbounded model identification, forcing, sharp
preservation or whole numbered result is asserted.

## Verification

Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The scripts record the original warm workspace paths. The sole newly built
module passed trust-zero compilation with both implicit options disabled,
kernel checking enabled and warnings fatal. Native compilation, a fresh
named leanchecker replay and the separate audit also exited zero. The
audit examines all 17 named declarations and expands all 11 theorem
proofs. The axiom union is propext, Classical.choice and Quot.sound.

SHA256SUMS records the full checkpoint, including the identities of four
generated outputs retained only at the build site. ARCHIVE-SHA256SUMS
covers all other archive members. Compiled artifacts, caches and unchanged
public sources are excluded.
