import MartinLR.Recovery.OpenPersistence
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

open Listing.Lottery.Shift
variable {h : Real M}

open Listing.Lottery (Coins pile pile_card)
open Listing.Lottery.Grid (digit digit_get digitD draw_design)
open Listing.Lottery.Shift.Energy (Measured Window point_eq point_id pointD)
open FirstJump.Coding.Internal (fair)
variable {φ : Real M → N M} {δ : N M}

theorem tail_local (p : N M) (l : Local n P) :
    Local (plus p n) (fun x => P (Exit.tail x p)) := by
  intro x y h
  apply l
  intro i u
  rw [Exit.tail_bit,Exit.tail_bit]
  exact h _ (strictR _ u)

theorem tail_size (p : N M) (t : Region M P) (l : Local n P) :
    size (fun x => P (Exit.tail x p)) (plus p n) = stretch (size P n) p := by
  let Q := fun x => P (Exit.tail x p)
  have r : Region M Q := fun x => t (Exit.tailD x (Num.const p))
  have e : fairSum (plus p n) (ind Q) = size Q (plus p n) :=
    ind_mass (fair _) r (tail_local p l)
  have u : blockSum p n (ind Q) = fun _ => size P n := by
    funext i
    have g : (fun j => ind Q (combine p n i j)) = fun j => ind P (point (fair n) j) := by
      funext j
      unfold ind Q FirstJump.Coding.Internal.combine extTape
      rw [branch_post]
      rfl
    rw [blockSum,g]
    exact ind_mass (fair _) t l
  rw [split_sum_fair (indM r) (Energy.indW (tail_local p l)),u,sum_const] at e
  exact e.symm

theorem tail_thin (p : N M) (t : Thin P j) : Thin (fun x => P (Exit.tail x p)) j := by
  obtain ⟨U,w,e⟩ := t
  let F := fun n x => IU821FO.stage U j n (Exit.tail x p)
  have g : ChoiceDef M F := fun n x => IU821FO.stageD (RV.const U) (Num.const j)
    n (Exit.tailD x (Num.const p))
  have m : nested F := fun r _ => stage_mono r _
  have l (n) : Local (plus p n) (F n) := tail_local p (stageL U j n)
  have b (n) : Thin (F n) j := by
    apply clopen_thin (fun x => g (Num.const n) x) (l n)
    unfold F
    rw [tail_size p (stageR _ _ _) (stageL _ _ _),stretch_swap,comm p n,pow,stretch_assoc 1 n]
    exact stretch_mono p (clopen_price (stageR _ _ _) (stageL _ _ _)
      (show Thin (IU821FO.stage U j n) j from ⟨U,w,fun _ h => stage_open _ h⟩))
  exact (union_price g m (fun n => (l n).overt) b).sub fun _ h => (covered ..).mp (e _ h)

end MartinLR.Recovery.Hidden
