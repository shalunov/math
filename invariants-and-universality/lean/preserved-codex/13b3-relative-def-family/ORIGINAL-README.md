# The family of definable subsets in a relative level

The single new source is src/IUActualRelativeDefFamily.lean.
Its only import is IUActualRelativePredicateTruth, Git blob
70a66e634117be23fd1e0ef452345d8b56e067f8 at shalunov/math commit
fd17149a99f78c8a33f69e62b09d94262126e138, under
invariants-and-universality/lean/preserved-codex/13b3-relative-predicate-truth/src/.
The ordered manifest identifies all 19 frozen sources, their public paths
and commits, direct book imports and retained objects in dependency order.

## Scope

This is the bounded Def collection step following the two-track decoding
at Geometry-of-Measure-Extensions.tex lines 3582–3590, Git blob
da972ca469bce352e9ab5ee6363e88fdb1e833f6. The namespace is
IU.CardinalFoundation.Relative. The original Internal.World W has the
level observation laws, an inaccessible cardinal, the printed goodness
for all predicates contained in its initial ordinal, and W.A bounded below
that ordinal. The carrier is W.X = W.level W.A W.κ.ord. The sets D and P
are any two members of W.X. The predicate used over D is membership in P.

* DefinableOver.guard_in_transitive moves each definition to any transitive
  set containing D and P. The free variable is explicitly restricted to D,
  including outside D where the guarded formula is false. No element of D
  is chosen in advance. D may be empty or nontransitive.
* Internal.World.relativeDefFamilyBound takes the larger of the two
  input heights. The successor of this common level is itself a member
  of W.X and contains every definable subset independently of the arity,
  formula and tuple. This step uses no goodness assumption on the earlier
  level.
* Internal.World.relativeDefFamily uses Separation on that successor
  inside W.X with relativeDefMember and actual parameters D and P. It
  proves there is a unique s in W.X characterized by membership iff
  DefinableOver P.val D.val z for every ambient ZFSet z.
* Internal.World.realize_relativeDefFamilyFormula proves the same
  characterization for a fixed first-order formula on [s,D,P].
  Internal.World.unique_relativeDefFamilyFormula proves unique realization.
* Internal.World.decodedDefFamily uses the fifth output of the checked
  two-track reader when W.A is the packed B. One recovered P with value A
  serves every domain. The fixed decodedDefFamilyFormula on [s,D] has
  exactly one solution per D and captures the whole family.

This argument requires neither an internal power set nor a new Replacement
instance. It does not construct a hierarchy history for P or establish an
identification of L[A], forcing transfer, sharp preservation or a numbered
result.

## Checks

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The scripts record the original environment and paths. Only the new module
was compiled and replayed. Strict Lean, native compilation, separate named
kernel replay and audit all exited zero. The audit checks 11 declarations
and prints all eight theorem proofs. Its axiom union is propext,
Classical.choice and Quot.sound. SHA256SUMS records the full original
checkpoint including identities of four generated outputs retained only
in the worker. ARCHIVE-SHA256SUMS covers the remaining archive members.
Public inputs, binary objects and caches are omitted from the ZIP.
