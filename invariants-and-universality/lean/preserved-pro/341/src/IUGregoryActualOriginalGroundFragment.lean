import IUGregoryActualOriginalWFFormulaRead
import IUGregoryActualOriginalAddressEqualityTape
import IUGregoryFragmentRecords

namespace InvariantsUniversality.GregoryFragment

/-- Enumerate in the original unary-language shape, not the raw
physical symbol-address tape. This is the actual Fragment chosen before
looking at any old and new bit models. -/
noncomputable def RawBank.originalGroundFragment
    (D : RawBank) (wf : WellFounded D.Depends) (nums : ℕ→ℕ) : Fragment :=
  fun n i=>(D.formulaOfWF wf n i).recoverPhysicalAddresses nums

end InvariantsUniversality.GregoryFragment
