import MartinLR.Transfer.LeafWeight
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

theorem zero_leaf (k : N M) (D T : Real M) :
    ¬Fails J O D T k (labelAt J k (J.last k)) := by
  rw [Fails,terminal,Schedule.score,Energy.mass,sum_const]
  rw [show pow (span J O.width k)*0=0 by grind,show pow (Walk.exponent _) * 0=(0:N M) by grind]
  exact lt0 _

theorem full_leaf (h : i<J.last k)
    (z : cutOf (labelAt J k i)=S 0)
    (r : O.r ((J.board k).idAt i)=Walk.exponent (labelAt J k i))
    (s : Journal.SucceedsAt C.K D O ((J.board k).idAt i)) (T : Real M) :
    ¬Fails J O D T k (labelAt J k i) := by
  have b := leaf_fair J O h s T
  rw [r] at b
  let c := coins J O k
  let P := Cut.mask C.K (S 0)
  let V := O.values (J.board k).idAt D i
  let d := J.amount k i
  have e : Measured V := fun v => O.scalar (J.board k).idPC.1 D (Num.const i) v
  have m := measured_in c (F:=fun y => V (fill P T y))
    (fun v => e (fillD (Cut.maskD C.K (S 0)) (RV.const T) v))
  have t : Schedule.score c P (fun x => d*V x) T=d*Schedule.score c P V T :=
    sum_lmul d m _
  rw [Fails,collapsed J O h,z,t]
  change ¬pow (span J O.width k)*d < pow (Walk.exponent (labelAt J k i)) *
    (d * Schedule.score c P V T)
  rw [show ∀ x y : N M, x*(d*y)=x*y*d by intros; grind]
  exact nlt (mul_rle b d)

theorem leaves (H : Catalogue w) (u : TLe (join w X) Y) (a : TLe A₀ Y)
    (y : C.o=IU823FO.bit Y) (h : i≤J.last k) (z : cutOf (labelAt J k i)=S 0)
    (s : Journal.SucceedsAt C.K D (J.observer H u a y) ((J.board k).idAt i)) (T : Real M) :
    ¬Fails J (J.observer H u a y) D T k (labelAt J k i) := by
  rcases h with rfl|l
  · exact zero_leaf J _ _ D T
  exact full_leaf J _ l z (J.header_values u a y H (le_of_lt l)).2.2.2 s T

end Visits
end MartinLR.Transfer
