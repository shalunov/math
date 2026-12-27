# The smaller concrete upper cardinal

The endpoint is IU.CardinalFoundation.Silver.geo_card_l_initial in
src/IUActualAllSetSharp.lean. It treats geo:card-l:initial, §13.B.4 of
Geometry-of-Measure-Extensions.tex, lines 3575–3629 at
6fcbf322f7427c66d562949b1380a8b2cf5c36c9 in shalunov/math.
The TeX blob is da972ca469bce352e9ab5ee6363e88fdb1e833f6. Historical
13b3 labels in the upstream path refer to the relative model ingredients.
There is no forcing argument here.

## Statement and interpretation

For inaccessible κ and every predicate B ⊆ κ having the printed Good
sequence on the actual CutTemplate.levels B κ.ord, the literal binary
membership structure on ZFSet.vonNeumann κ.ord satisfies the closed sentence
everySetHasASharp hk. Its sharpFormula hk has just two variables x,s.
The test uses the class of indiscernibles characterization. It is a
noncomputably chosen formula at the given inaccessible cardinal, using the
existing definability witnesses. There are no named parameters in the
sentence. The proof makes no syntactic uniformity assertion comparing
the selected formula at different inaccessible cardinals.

* sharpFormula_iff and sentence_iff give the meanings for arbitrary sets.
  candidate_iff gives a stronger equivalence under the printed hypotheses.
  Only the latter equivalence uses goodness to recover a term bank from a
  passing class. The root x is arbitrary in Vκ. For a bounded ordinal
  predicate and any prescribed upper name δ, bounded_sharp fixes every
  ordinal through δ.
* A sharp set s is coded as the complete elementary diagram on one fixed
  block together with a set of ordinal indiscernibles representing every
  finite increasing tuple length. DiagramSet uses the original row, syntax
  and environment encodings, including the empty tuple. The two diagrams
  refer to the same class, two cuts and representatives. One is for the
  auxiliary bounded ordinal predicate P, the other for the actual x.
  The latter is the set submitted as s. Neither is an arbitrary enumeration
  or a truth set for an entire proper class.
* A finite vector p of sets names a candidate class by a membership formula.
  Its fields need not be trusted as selectors, collapse graphs or a theory.
  Valid checks the class independently on all relative cuts for both
  predicates. Local comparison checks every formula on every finite valuation.
  local_iff proves equivalence with elementary inclusion into the actual
  relative universe and tail indiscernibility there with every parameter in
  the earlier level. This also fixes the named ordinals. The class is
  unbounded in all ordinals of Vκ. It is never collected into a set of Vκ.
* The root certificate checks a real ordinal-domain isomorphism to the least
  transitive set containing x and the marked entry. This graph and its image
  belong to the fixed P-block. The producer uses the original ordinalTrack.
  The validator allows any bounded P with the checked root graph and both
  independently validated diagrams. It relies on no uniqueness of a numeric
  presentation. The L[x] convention is the same two-relation levels x, with
  x interpreted by restriction. The fixed auxiliary block handles the entire
  transitive closure even for a nonordinal parameter.
* Representatives start at the fixed cut and have no last element. The
  theorem reps_sequence gives an increasing ω sequence. diagram_complete,
  diagram_neg and em_complete show exact transfer, positive and negative,
  to arbitrary increasing tuples including named, repeated or permuted
  slots. There is no claim of bytewise uniqueness of a sharp presentation.

## Proof map

1. IUActualSharpLevels uses true finite syntax, valuation and rule tables.
   trace_iff and level_iff interpret actual relative levels in Vκ. The
   recurrence is union over all previous Def stages, also at zero.
2. IUActualSharpHeights proves height_point by compressing the boundary
   generator together with the finite support. Below that generator every
   member comes from the earlier limit hull. Conversely the generators are
   cofinal on its ordinals. local_tail moves the finite support while fixing
   all earlier parameters.
3. IUActualSharpCriterion identifies the accepted heights for the generated
   witness by the original Determined. real_class and root_class transfer
   the class to the presentation and root. The proof of local_iff passes
   from the elementary chain of actual cuts to its union.
4. IUActualSharpValidation gives the intrinsic comparison and valid_iff,
   without assuming the proposal arose from a generated bank.
5. IUActualSharpSet verifies arbitrary membership in a diagram, proves
   existence in Vκ, and reads every finite query using the representatives.
6. IUActualSharpCertificate verifies the marked graph, least transitive
   closure, fixed names and both diagrams. sharp_iff is the arbitrary-input
   equivalence in the intermediate language.
7. IUActualAllSetSharp uses presented_all once for each root, constructs the
   diagrams, erases the extra relation and proves the sentence. segments
   produces a genuine graph in Vκ for each internal ordinal length.
   all_cuts proves coverage. closed_term, unbounded_term and remarkable_term
   apply to definable function graphs. early_in_class and class_bank obtain
   an actual selector expansion and bank on a sequence of this very class,
   strictly above the fixed block. BankFor includes Generated, Checks and
   Determined. Their frozen definitions give all internal term checks,
   well-founded collapses, initiality at limits, the actual relative levels
   and no spurious ordinals below the named bound. No external selector,
   theory, model or transfer assumption occurs in the endpoint.

## Provenance

The original environment used Lean 4.35.0 and Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679. The first new source imports only
IUActualRelativeCutTemplate, public at fd5bd4c3f38b8f17d3a936218ebc4e7fdb6a8395,
Git blob ca3dc2a0604579d8d37bbdd529994ae6197fabfc. Its 25 earlier inputs
remain unchanged. The canonical 33-row path and hash order is in
evidence/ordered.tsv. The last seven rows are the new sources in this
archive. The old sources remain at their listed public pins.

Each new module received a strict trust-zero compilation with both implicit
options off, kernel checks on and warnings fatal, native C object compilation,
its own stock named kernel replay and a fresh import with expanded declaration
and axiom reports. evidence/receipts.tsv gives the raw log identities.
evidence/axioms.tsv gives every named axiom set. evidence/validation.log
records the independent checks performed by validate.py. Source, import and
binary digests are also in each raw log. SHA256SUMS records the original
checkpoint including the deliberately excluded build outputs. The portable
MEMBERS.sha256 checks each included file besides itself. Scripts document
the original paths and assume the frozen environment. No build objects,
provider copies, caches, alternate drafts, temporary transfers or credentials
are included.
