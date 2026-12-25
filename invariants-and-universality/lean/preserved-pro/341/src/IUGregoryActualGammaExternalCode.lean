import IUGregoryActualAnalyticLiteralAddressDigit
import IUGregoryAnalyticCommitmentSentence


namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open scoped Classical
universe actualGammaCertU

/-- Fixed external presentation of the validator's actual input:
one enumerated forbidden-bank bit tape and the *original* external
syntax addresses of the real commitment sentence. Borelness of
these fields says nothing about membership in an admissible set. -/
abbrev ActualAnalyticGammaCode := (ℕ→Bool) × (List ℕ→ℕ)

noncomputable def actualAnalyticGammaCode (index : ℕ→ForbiddenCylinder)
    (F : Set ForbiddenCylinder) : ActualAnalyticGammaCode :=
  ( (fun n=>decide (index n∈F)), (fun w=>Formula.addressDigit w (analyticCommitmentSentence F)) )

end InvariantsUniversality.GregoryFragment
