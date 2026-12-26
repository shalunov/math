import OrbitJoin224
import Physical224
open IU16410 IU823FO IU224
namespace Joined224
universe u
variable {M : Model.{u}} {I G a e J H b d T U : M.obj}

instance parityRules : Parity M := ⟨ev0, evS, sn 0, join_spec⟩

theorem finite (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (act : Action M J H) (p : Preserves M J H b) (u : UF M T U)
    (ad : AD M) (fin : Small M J) :
    RK M I G a e J H b d T U ↔
      ∃ f, M.mem f (Witness M I G J H T) ∧ Family M I G a e J H b d T U f :=
  finite_RK (raw.mp ha) (raw.mp hb) act p u ad fin

end Joined224
