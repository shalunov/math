import IUGregoryActualGammaOneBaireComplete
import IUGregoryActualGammaOneBaireSound

namespace InvariantsUniversality.GregoryFragment
open Set Function
open InvariantsUniversality.OpenJoining1042.RawGuard

/-- The single Baire witness for the literal sentence at the original input code. -/
theorem actualGregoryOneBaireAcceptance_iff_uncountable
    (index : ℕ→ForbiddenCylinder) (onto : Surjective index) (F : Set ForbiddenCylinder) :
    (∃ w : Baire, (actualAnalyticGammaCode index F,w)∈actualGregoryOneBaireAcceptance) ↔
    ∃ (D : Type) (R : RelationTape D), ¬Countable D ∧ RawSatisfies R (analyticCommitmentSentence F) := by
  constructor
  · rintro ⟨w,ok⟩
    exact actualGregoryOneBaireAcceptance_sound index F w ok
  · rintro ⟨D,R,hu,truth⟩
    exact actualGregoryOneBaireAcceptance_complete index onto F D R hu truth

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actualGregoryOneBaireAcceptance_iff_uncountable
