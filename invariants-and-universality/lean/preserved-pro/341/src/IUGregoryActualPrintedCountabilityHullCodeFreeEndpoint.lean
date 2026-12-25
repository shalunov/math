import IUGregoryActualPrintedCountabilityHullAndSentence
import IUGregoryActualPrintedCountabilityHullExactBank

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryCollapse
open InvariantsUniversality.HomogeneousHost InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe gregoryArHullCodeFree

/-- A real closed code and an actual cylinder roster for the
original analytic set on the printed injective host. -/
def PrintedClosedInjectivePresentation (A : Set ValueList)
    (F : Set ForbiddenCylinder) (e : ℕ→ForbiddenCylinder) : Prop :=
  Surjective e ∧ ∀ q : ValueList,Injective q→(q∈A↔∃ w,AvoidsForbidden F q w)

def PrintedNoUncountablePotential (F : Set ForbiddenCylinder) (e : ℕ→ForbiddenCylinder) : Prop :=
  ∀ (S : Set Cantor) [Infinite S],
    CollapseCondition.potentialProjectionValue (Subtype.val : S→Cantor) e F=⊤→S.Countable

/-- Either formulation of the printed potential-smallness
hypothesis can be used. At the exact injective scope, passing to
another literal closed code preserves it; and actual analytic
sets have at least one genuine closed-cylinder presentation. -/
theorem actual_printed_analytic_potential_smallness_codeFree
    (A : Set ValueList) (analytic : AnalyticSet A) :
    (∃ F e,PrintedClosedInjectivePresentation A F e ∧ PrintedNoUncountablePotential F e) ↔
    ∀ F e,PrintedClosedInjectivePresentation A F e→PrintedNoUncountablePotential F e := by
  constructor
  · rintro ⟨F,e,⟨eOnto,showF⟩,safe⟩ G d ⟨dOnto,showG⟩
    exact (actual_printed_countabilityHull_safe_independent_of_closed_presentation
      A F G e d eOnto dOnto showF showG).mp safe
  · intro every
    obtain ⟨F,rep⟩ := actual_analytic_enumerations_have_closed_bank A analytic
    let : Countable ForbiddenCylinder := forbiddenCylinder_countable
    let : Nonempty ForbiddenCylinder := ⟨⟨0,Fin.elim0,Fin.elim0⟩⟩
    obtain ⟨e,onto⟩ := exists_surjective_nat ForbiddenCylinder
    have presents : PrintedClosedInjectivePresentation A F e := ⟨onto,fun q _=>rep q⟩
    exact ⟨F,e,presents,every F e presents⟩

/-- The ar:hull output needs only the invariant hypothesis,
without a particular supplied choice of representation as part
of the mathematical conclusion. Only one genuine witness is
used, and its printed ambient Borel code is explicitly clipped. -/
theorem actual_printed_countabilityHull_codeFree
    (A : Set ValueList) (hOnly : ∀ q∈A,Injective q)
    (safe : ∃ F e,PrintedClosedInjectivePresentation A F e ∧ PrintedNoUncountablePotential F e) :
    ∃ b : EnumerationTest,
      MeasurableSet {q | b.eval q} ∧ A⊆{q | b.eval q} ∧
      (∀ q,b.eval q→Injective q) ∧
      (∀ (S : Set Cantor) [Infinite S],
        RawSatisfies (bitTape (Subtype.val : S→Cantor)) (borelHullSentence b) ↔
          enumerationBooleanValue (CollapseCondition.groundBitEvent (Subtype.val : S→Cantor)) b=⊤) ∧
      ∀ (D : Type gregoryArHullCodeFree) (R : RelationTape D),
        RawSatisfies R (borelHullSentence b)→Countable D := by
  obtain ⟨F,e,⟨onto,rep⟩,h⟩ := safe
  exact actual_printed_countabilityHull_of_literal_closed_bank A hOnly F e onto rep h

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.actual_printed_analytic_potential_smallness_codeFree
#print axioms InvariantsUniversality.GregoryFragment.actual_printed_countabilityHull_codeFree
