# Bounded relative histories with an independent predicate

The only new source is src/IUActualRelativePredicateHistory.lean. Its direct
import IUActualRelativeDefFamily has Git blob
d8f364a45a99e07212acad04508e1c229fb09780 in shalunov/math commit
ebfbf1aad945cf66fd2b36161db070db08126c53 under
invariants-and-universality/lean/preserved-codex/13b3-relative-def-family/src/.
The earlier IUActualRelativeBoundedHistory has Git blob
19fb8cf924b39e4aa973e09020fccc642eb9dcf9 at commit
9ebc62255c7a109d890869daf6647680d58971f2 under
invariants-and-universality/lean/preserved-codex/13b3-bounded-relative-history/src/.
Both public blob identities were checked at those immutable paths. The
ordered manifest records the exact dependency order, paths, source hashes
and retained object hashes for all 20 frozen providers and the new result.

## Scope and theorem guide

This proof supplies the bounded history step following the marked decoding
at Geometry-of-Measure-Extensions.tex lines 3582–3590, Git blob
da972ca469bce352e9ab5ee6363e88fdb1e833f6. The namespace is
IU.CardinalFoundation.Relative.Internal. The existing World W supplies
LevelObservation, inaccessibility, the printed goodness hypothesis for
all predicates contained in the initial ordinal and a bound below that
ordinal on W.A. The ambient structure remains structureOn W.A W.X with
W.X = W.level W.A W.κ.ord. The independent P is any member of W.X.

* historyFor takes [graph, exclusive ordinal cut, P]. Its successor
  clause invokes relativeDefFamilyFormula. Its limit clause tests the
  union of prior values. World.certificateFor_at and certificateFor_iff
  establish soundness before any existence argument. A preceding value
  is internal because its pair occurs in the graph. At a limit, membership
  in one such value brings each external member into X. World.historyFor_iff
  characterizes all elements of the graph and excludes off-domain entries.
* terminalFor takes [output pair, final index, P]. World.collectFor uses
  shorter through-histories to prove functionality for Replacement in X.
  World.historyRange separates actual values from the double union of
  the graph. World.nextFor_mem uses the empty set, the proved Def family
  and the union of the range in the three cases.
* World.boundedFor constructs the strict prefix, the current stage as
  an element of X and the enlarged graph by transfinite induction.
  World.historyFor_exists_unique characterizes domains with a unique
  certificate as precisely the ordinal elements of X.
* World.historyFor_below reads b < a. World.historyFor_through reads
  b ≤ a using the successor cut below κ.ord. Both read arbitrary external
  ordinals and values. World.historyFor_restrict gives coherent shorter
  graphs. World.decodedHistoryFor specializes to the fifth output of the
  original marked reader for the packed ambient B.

No extra goodness hypothesis on P or earlier stages, power set closure or
prior membership of the stages for P is assumed. The theorem concerns
bounded histories only. It leaves full relative class interpretation,
forcing transfer, sharp preservation and the numbered theorem open.

## Verification

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The scripts record the original warm worker and local paths. Only the new
module was compiled and replayed. Strict Lean and native compilation,
independent named kernel replay and audit all exited zero. The audit
checks 32 declarations and prints all 26 theorem proofs. The axiom union
is propext, Classical.choice and Quot.sound. SHA256SUMS also identifies
the four generated outputs kept in the worker. ARCHIVE-SHA256SUMS covers
all other ZIP members. No compiled files, caches or prior sources are
included in the package.
