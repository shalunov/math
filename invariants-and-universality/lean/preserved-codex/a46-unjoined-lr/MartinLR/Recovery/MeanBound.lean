import MartinLR.Recovery.ScaledLow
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

theorem half_add {α β : N M} (a : stretch α (S p) ≤ B) (b : stretch β (S p) ≤ B) :
    stretch (plus α β) p ≤ B := by
  have e := sum_mono a b
  rw [←stretch_add,stretch_s] at e
  apply cancel_stretch (n:=S 0)
  rw [stretch_s,stretch_s,stretch_zero,stretch_zero]
  exact e

theorem mean_small (a : GridDef H)
    (b : ∀ u, stretch (actual H d n q i x r u) (S p) ≤ pow q)
    (t : ∀ j, j < k → controlledAt H (plus d (ev j)) n q i (plus (S (S (S p))) j) ∧
      controlledAt H (plus d (S (ev j))) n q i (plus (S (S (S p))) j)) :
    stretch (raw H (plus d (ev k)) n q i x r) p ≤
      stretch (pow q) (pos (strong H) (plus d (ev k))) := by
  let l := pos (strong H) (plus d (ev k))
  have e := position_le (strong_clock a) (leP d (ev k))
  have u := scaled_low (raw_low a d n q i (S p) x r b) e
  have c := tally_low a (refl l) t
  have z := telescope a n q i x r (refl l)
  have v := ll (stretch_mono p (ll (to_distance _ _) (monoR _ z))) (half_add u c)
  unfold stage at v
  rw [(IU823FO.cut_le _ _).mpr (refl _),stretch_zero] at v
  exact v

end MartinLR.Recovery.Hidden
