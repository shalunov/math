# Independent predicate truth in the same relative level

The new file is src/IUActualRelativePredicateTruth.lean. Its sole direct
import is IUActualRelativeTwoTracks at shalunov/math commit
dcfa27954929e6133665b091ec40cdb03ecb01d3, under
invariants-and-universality/lean/preserved-codex/13b3-relative-two-track-parity/src/
with Git blob 534ee53813a93650ebbf261ccd80fcf61533d9ef.
The ordered manifest lists the public commits, paths, source identities,
retained object identities and dependencies of all 18 unchanged providers.
Each provider Git blob was checked against GitHub at its recorded ref.

## Results

The namespace is IU.CardinalFoundation.Relative. The existing Internal.World
fixes the relative hierarchy and its observation laws, an inaccessible κ,
goodness for all predicates bounded by κ.ord, and a predicate W.A bounded
by an ordinal below κ.ord. The ambient structure is always structureOn W.A W.X,
where W.X is W.level W.A W.κ.ord. D and P are arbitrary members of W.X.
D may be empty or nontransitive. P need not be a subset of D.

* Internal.World.predicateTables produces the actual valuation roster,
  closed row domain, and exact true part in W.X. The proof uses the original
  valuation and syntax blocks, induction on formulas, and Separation with
  parameters D and P to collect locally certifiable rows. The external
  TrueRows set specifies the intersection extensionally. No global table
  is used as an internal parameter. A finite formula may have infinitely
  many valuations.
* Internal.relativeCheckedSat_iff decodes the six arguments D, free width,
  bound width, syntax, environment, P. Internal.relativeCheckedSat_row
  gives the realization equivalence on every genuine valuation.
* LevelObservation.realize_relativeDefMember identifies the fixed formula
  on [y,D,P] with DefinableOver P.val D.val y.val.
  Internal.World.relativeDefinableOver_mem independently proves membership
  in W.X of each such externally specified subset. predicateAt translates
  predicate atoms to membership in the free variable P. within guards
  quantifiers by D. Separation is in the original W.X.
* Internal.World.decodedPredicateTruth applies this to the exact original
  two-track packing at Geometry-of-Measure-Extensions.tex lines 3582–3590
  (blob da972ca469bce352e9ab5ee6363e88fdb1e833f6). The sole predicate of
  the ambient structure is the packed B. The fifth output of its unique
  reader supplies A uniformly for every D. decodedDefMember existentially
  binds the five outputs and takes only [y,D] as free arguments.

The result concerns individual subsets. It does not construct a set of all
definable subsets, a hierarchy history for P, an identification of L[A],
or a forcing or sharp preservation theorem.

## Verification

Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The scripts record the original warm worker and its local paths. Only the
new source was built and replayed. The strict and native compilers, named
kernel replay and audit all exited zero. The audit checks all 32 named
declarations and expands the 25 theorem proofs. The combined axiom set is
propext, Classical.choice and Quot.sound. The checkpoint index SHA256SUMS
also identifies the four generated outputs kept in the original worker.
ARCHIVE-SHA256SUMS covers all other ZIP members. No compiled files, public
predecessor sources, or stock caches are included in the ZIP.
