import DecideBits824
import IU11121Truth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
open IU11121.Forcing
variable {V : ZFCModel.{0}} (h : ZF V.toSets) (z : choice V.toSets)

def coinOrder : IU11121.Forcing.Order V.toSets where
  valid := condition V.toSets
  below p q := aeLe V.toSets (event V.toSets p) (event V.toSets q)
  refl := fun _ _ => ae_of h fun _ _ => id
  trans := fun _ _ _ => ae_trans h z

end Brief824.Degree
