import IUGregoryActualClosedForbiddenSquareBank
import IUGregoryOriginalBaireStock


namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical

/-- Every original analytic family of enumeration tapes has an actual
closed square-cylinder presentation. This is a projection, not a
uniform selection of witnesses. -/
theorem actual_analytic_enumerations_have_closed_bank (A : Set ValueList) (hA : AnalyticSet A) :
    ∃ F : Set ForbiddenCylinder,∀ q,q∈A↔∃ w,AvoidsForbidden F q w := by
  rw [AnalyticSet] at hA
  rcases hA with empty|⟨f,cf,fr⟩
  · refine ⟨closedForbiddenBank (∅ : Set (ValueList×Baire)),fun q=>?_⟩
    have exactCode (w : Baire) :
        AvoidsForbidden (closedForbiddenBank (∅ : Set (ValueList×Baire))) q w↔
          ((q,w) : ValueList×Baire)∈∅ :=
      closedForbiddenBank_exact isClosed_empty q w
    simp only [empty,exactCode,mem_empty_iff_false,exists_false]
  · let K : Set (ValueList×Baire) := {p | p.1=f p.2}
    have cl : IsClosed K := isClosed_eq continuous_fst (cf.comp continuous_snd)
    refine ⟨closedForbiddenBank K,fun q=>?_⟩
    rw [←fr]
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w,(closedForbiddenBank_exact cl _ _).mpr rfl⟩
    · rintro ⟨w,hw⟩
      have read : q=f w := (closedForbiddenBank_exact cl _ _).mp hw
      exact ⟨w,read.symm⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_analytic_enumerations_have_closed_bank
