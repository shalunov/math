# The theory from one bounded cut and its marked interpretation

## Source and evidence

The new source is src/IUActualRelativeCutTemplate.lean (135850 UTF-8 bytes,
2704 lines). Its Git blob is ca3dc2a0604579d8d37bbdd529994ae6197fabfc.
Its SHA-256 is e9232959504e6e8b6eb72fb278778c975c8b4b8046dace6e33a83c2d042a8f43.
Its only import is IUActualRelativeSamePointSkolem, Git blob
df66ca66be8e783d6ea86da32103248664e5c9b0 at shalunov/math commit
f2a98717278b505298a77e9e37b5b60eb26efd42 under
invariants-and-universality/lean/preserved-codex/13b3-relative-same-point-skolem/src/.
The 25 public providers in evidence/ordered.tsv precede this new module.
Each row identifies the original path, Git blob, SHA-256, bytes, imports and
compiled object SHA-256. All original providers and objects were retained.
The object SHA-256 for the new module is
891d13d13e5986d998212cc3de382da47800f1eb99b7dd2f1551d1cd7819ca06.

Lean 4.35.0 was used with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
Preflight verified the original chain and 16 retained checkpoint indexes.
The strict compilation used trust zero, both implicit options off, kernel
checking enabled and fatal warnings. Generation and native compilation,
the separate named leanchecker replay, and the expanded declaration and
axiom audit exited 0. The replay named only IUActualRelativeCutTemplate.
The 189 named declarations include 112 theorems. The combined axiom set
is propext, Classical.choice and Quot.sound. The verification scripts
record the original workspace paths and are included for provenance.
The raw source-bound receipts, expanded proofs, ordered inputs and named
axiom table are under evidence/. SHA256SUMS includes the four locally
retained generated files under out/. The portable handoff excludes those
four and all predecessor copies. ARCHIVE-SHA256SUMS covers every other
member of the portable archive including the original SHA256SUMS.

## Mathematical scope

The printed reference is Geometry-of-Measure-Extensions.tex, lines 3575–3629
at shalunov/math 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, Git blob
da972ca469bce352e9ab5ee6363e88fdb1e833f6, geo:card-l:initial. All new
names below belong to IU.CardinalFoundation.CutTemplate.

* Lines 19–31 of the Lean file give the literal powerset-separation and
  ordinal recursion levels and its LevelObservation proof observed.
  For the printed hypothesis the new producers use only inaccessible κ and
  Good levels Q κ.ord for every Q contained in κ.ord.toZFSet.
* For the coding and interpretation at printed lines 3582–3590, packed
  applies the frozen packedSkolemCuts once. The same p and q, the actual
  selector interpretation and exact bank are retained. The constructor
  bounded supplies a one-point auxiliary track for any bounded predicate.
* For lines 3592–3601, cut, inputs, evalGraph and theory use q at ω, the
  initial ω points and the literal names through the bound. The set is
  separated from structured finite syntax by local evaluation and bounded
  satisfaction. theory_read and complete cover arbitrary increasing tuples
  including width zero, negations and arbitrary term vectors. No global
  satisfaction object in the relative level is used. The auxiliary legacy
  numbering field of HullConclusions is separate from this set.
* For the term laws and all lengths, same_hulls and verified consume the
  generated bank. no_spurious fixes names and predicate below the bound.
  initial_at_limits proves inclusion and ordinal initiality. cover_heights
  ranges over all internal heights. stage_determined and determine show
  that every passing stage witness for the constructed data has the actual
  term domain, projection, quotient, membership, hull and collapse. Its
  hull equals levels A at its actual rank. The verified outputs also pass
  the original term laws and truth checks on canonical prior, move and
  satisfaction-link tables. Auxiliary tables are not asserted unique.
* evaluations_iff, tree_iff, isTest_iff and certified_iff check finite
  applications, formula syntax, the complete test universe, ω and the
  auxiliary syntax. template_iff recognizes the unique theory by a formula
  over the membership reduct of Vκ. The six arguments are the ordinal
  name bound, selector graph, predicate, candidate theory, source cut and
  point graph. All internal lengths are quantified in this test.
* For the final arbitrary-set step, actual_root collects the actual graph
  inside the relative model by Separation and functional Replacement.
  root_truth, root_elementary, root_points and root_union supply the
  formula translation, reflected cuts, identical ordinal points and
  coverage by interpreted limit hulls. presented_all supplies the actual
  least transitive closure, marked enumeration and track. linked_all proves
  unique joint recognition of the given set and its theory with that
  presentation and source data. It proves truth for translated formulas
  on every increasing tuple when the term values belong to the interpreted
  root class. Relative levels here use the unary predicate convention.

## Remaining obligation

Presented and Linked are external specifications of actual sets and of the
formulas they realize. The linked test still takes the true bound, selector
graph, predicate, cut, first ω points, width and two address graphs as
inputs. A faithful internal all-set sharp assertion would need to validate
admissible source and presentation data internally and prove soundness for
arbitrary accepted candidates. Existentially dropping those fixed inputs
alone would leave possible false positives. This checkpoint does not
claim that assertion, the complete printed lemma, or forcing preservation.
