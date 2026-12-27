import ScriptAD874
import IU862FairUnique
import IU892Completed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}

open IU862.Native.Bridge
theorem fair_for_model (z : ZF B.toSets) (ad : IU874.AD B.toSets) :
    ∃! μ, NativeFair B μ := native_fair_existsUnique (paired_ad z ad)

theorem fair_carrier {M : Sets.{u}} (z : ZF M) (ad : IU874.AD M) :
    ∃! μ, NativeFair (carrier z) μ := fair_for_model z ad

#check native_fair_cylinder
#check IU892Transfer.positive_monochromatic
#check IU892Transfer.arbitrary_completed
#check IU.SmallTests.DMeasure.Fine
#check IU.SmallTests.DMeasure.NoPointMass
#check IU.SmallTests.NullBorel

#print axioms fair_for_model
#print axioms fair_carrier
end IU874.Link
