import MartinLR.Recovery.Pointwise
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

theorem sum_error (u : Inside f) (v : Inside g) (l : ∀ i, i < pow p → distance (f i) (g i) ≤ e) :
    distance (accum f (pow p)) (accum g (pow p)) ≤ stretch e p := by
  apply Energy.dist_bound
  · have t := sum_le (n:=pow p) u (add_in v (const_in e))
      (fun i hi => ll (to_distance _ _) (monoR _ (l i hi)))
    rwa [sum_add v (const_in e),sum_const] at t
  have t := sum_le (n:=pow p) v (add_in u (const_in e))
    (fun i hi => ll (to_distance _ _) (monoR _ (by rw [distance_symm];exact l i hi)))
  rwa [sum_add u (const_in e),sum_const] at t

def raw (H : N M → Real M → N M → Fn M) (d n q i : N M) (x r : Real M) :=
  fairSum (pos (strong H) d) (actual H d n q i x r)

theorem fresh_step (a : GridDef H) (d n q i : N M) (x r : Real M) :
    distance (raw H (S d) n q i x r)
      (stretch (raw H d n q i x r) (width (strong H) d)) ≤
      stretch (weights H d (S n) q i) (pos (strong H) d) := by
  let p := pos (strong H) d
  let j := width (strong H) d
  have b := actualW a (S d) n q i x r
  rw [(strong_clock a).advance] at b
  have v := measured_in (fair p) (actualM a d n q i x r)
  unfold raw
  rw [(strong_clock a).advance,split_sum_fair (actualM a (S d) n q i x r) b]
  unfold fairSum
  rw [←sum_scale v]
  exact sum_error (block_in (actualM a (S d) n q i x r) p j)
    (scale_in v j) (fun l _ => conditional_le a d n q i x r (point (fair p) l))
end MartinLR.Recovery.Hidden
