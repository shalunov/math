import IUGregoryActualBorelHullSentenceGroundValue
import IUGregoryActualFirstGammaHullOnOwnWire
import IUGregoryActualGroundBorelModels
import IUGregoryActualInjectiveCollapsingBorelClip
import IUGregoryBorelHullSentenceStock

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryCollapse InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe printedCountabilityHullD

/-- ar:hull for the actual closed-tree presentation. The code is
only required to agree with A on injective lists. The reflected
Borel hull is explicitly clipped to that same printed host and
the derived sentence tests its named Boolean value exactly. -/
theorem actual_printed_countabilityHull_of_literal_closed_bank
    (A : Set ValueList) (hOnly : ∀ q∈A,Injective q)
    (F : Set ForbiddenCylinder) (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (rep : ∀ q : ValueList,Injective q→(q∈A↔∃ w,AvoidsForbidden F q w))
    (safe : ∀ (S : Set Cantor) [Infinite S],
      CollapseCondition.potentialProjectionValue (Subtype.val : S→Cantor) e F=⊤ →
        S.Countable) :
    ∃ b : EnumerationTest,
      MeasurableSet {q | b.eval q} ∧ A⊆{q | b.eval q} ∧
      (∀ q,b.eval q→Injective q) ∧
      (∀ (S : Set Cantor) [Infinite S],
        RawSatisfies (bitTape (Subtype.val : S→Cantor)) (borelHullSentence b) ↔
          enumerationBooleanValue (CollapseCondition.groundBitEvent (Subtype.val : S→Cantor)) b=⊤) ∧
      ∀ (D : Type printedCountabilityHullD) (R : RelationTape D),
        RawSatisfies R (borelHullSentence b)→Countable D := by
  obtain ⟨v,contains,oldBound⟩ := actual_literal_fixedHull_of_one_baire_certificate F e onto safe
  obtain ⟨b,read,eq⟩ := CollapseCondition.actual_collapse_clip_borel_to_printed_host v
  have bound (S : Set Cantor) [Infinite S]
      (top : enumerationBooleanValue (CollapseCondition.groundBitEvent (Subtype.val : S→Cantor)) b=⊤) :
      S.Countable := oldBound S ((eq S) ▸ top)
  refine ⟨b,EnumerationTest.eval_borel b,?_,fun q h=>((read q).mp h).1,
    actual_borelHullSentence_exact_ground_value b,?_⟩
  · intro q h
    exact (read q).mpr ⟨hOnly q h,contains q ((rep q (hOnly q h)).mp h)⟩
  · intro D R h
    obtain ⟨I,sep,actual⟩ := (borelHullSentence_exact R b).mp h
    let : Infinite D := I
    have read := (EnumerationTest.forceFormula_exact (unaryTapeRead R) b
      (Fin.elim0 : Fin 0→D)).mpr actual
    exact countable_model_of_literal_borel_potential_bound b bound (unaryTapeRead R) sep read

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_printed_countabilityHull_of_literal_closed_bank
