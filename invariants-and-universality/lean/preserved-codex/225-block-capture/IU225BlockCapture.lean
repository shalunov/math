import IU225BlockObservation
import S223Capture

open IU16410 IU823FO Classical
noncomputable section
namespace IU225.BlockObservation
open IU225 IU225.AEToFull
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4500

/-- Use the public AD capture theorem on exactly the indexed source
    array.  The only unproved shared input is actual FiniteSlices. -/
theorem block_fixed_support_of_ad {A B : ListCode M} {F : M.obj}
    (ad : AD M) (f : Arrow A B F) {q : N M} (hq : Has B.dom q)
    (s : IU222FO.FiniteSlices M) :
    ∃ L K Z, IU222FO.Fixed M (nativeSites A) L K Z ∧
      IU222FO.Typical M (nativeSites A) (fun r =>
        IU222FO.Partition M (nativeSites A) (nativeBases A) (blockMap A B F q) L K Z r) :=
  block_fixed_support ad f hq s
    (IU223FO.Lists.capture_of_ad ad ⟨nativeNumbering A,native_numbered A⟩)

end IU225.BlockObservation
