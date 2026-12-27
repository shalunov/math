import IU891Gates
import IU891Sufficiency
import IU891NotCategoryInRandom
import IU891RandomExclusion
import IU891MissingExclusion
import IU891FailureCode

/-! Assembly of the original two directions of §8.9.1. The sole
remaining obstruction is explicit and keeps the same model. -/
noncomputable section
namespace IU891.Ordered
universe u
set_option autoImplicit false
variable {M : IU823FO.Model.{u}} {W T : Word M} {F : M.obj}

theorem matching_or_noComputedInput (ad : IU823FO.AD M)
    (r : Realizes M W.outcomes W.full T.outcomes T.full F) :
    Matching W T (randomAssignment W T F) (categoryTable W T F) ∨
      NoComputedInput W T F := by
  rcases matching_or_witness ad r with m | a | b | c | d
  · exact .inl m
  · exact (not_CategoryInRandom ad a).elim
  · exact (not_RandomInCategory ad b).elim
  · exact .inr c
  · exact (not_MissingSmallTest ad d).elim

/-- A failure of the original equivalence yields the analytic obstruction
    and a realized input witness with the full prescribed image law. -/
theorem realized_obstruction_of_not_matching (bad : ¬ OrderedMatching M) :
    IU823FO.AD M ∧ IU881.Freeze.failureCode M ∧
      ∃ (W T : Word M) (F : M.obj),
        Realizes M W.outcomes W.full T.outcomes T.full F ∧
        (¬ ∃ R C, Matching W T R C) ∧ NoComputedInput W T F := by
  obtain ⟨ad,W,T,F,r,none,_⟩ := failure_witness bad
  have no := (matching_or_noComputedInput ad r).resolve_left (fun m => none ⟨_,_,m⟩)
  exact ⟨ad,failureCode_of_noComputedInput ad no,W,T,F,r,none,no⟩

/-- Conditional assembly. The remaining input is local to M. -/
theorem ordered_matching_of_no_failureCode
    (exclude : IU823FO.AD M → ¬ IU881.Freeze.failureCode M) :
    OrderedMatching M := by
  intro ad W T
  refine ⟨?_,ordered_matching_sufficiency ad W T⟩
  rintro ⟨F,r⟩
  rcases matching_or_noComputedInput ad r with m | h
  · exact ⟨_,_,m⟩
  · exact (exclude ad (failureCode_of_noComputedInput ad h)).elim

end IU891.Ordered
