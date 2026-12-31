import MartinLR.Recovery.CellSmall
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

open Consumer Chart
open FirstJump.Majorants.Internal (Converges quoteD limitD)
open FirstJump.Majorants.Internal.L2 (Band band_side approx approxW Graph grid)
variable {T : Real M → Fn M} {row : Fn M}

variable {Q₁ : Γ → N M}

def change (H : N M → Real M → N M → Fn M)
    (d n k : N M) (x r h z : Real M) :=
  distance (value H (S d) n k x r h z)
    (stretch (value H d n k x r h z) (width (strong H) d))

def Gentle (H : N M → Real M → N M → Fn M)
    (x r h z : Real M) (d n p k : N M) :=
  stretch (change H d n k x r h z) p ≤ stretch (pow (depth k)) (pos (strong H) (S d))

theorem gentle_grid (a : GridDef H) (t : ¬diffCut H d h n p k z) (x r : Real M) :
    Gentle H x r h z d n p k := by
  have s : controlledAt H d n (depth k) (cutIndex h z k) p := (total _ _).resolve_right t
  apply ll (stretch_mono _ (fresh_step a _ _ _ _ _ _))
  rw [stretch_swap]
  apply ll (stretch_mono _ s)
  rw [stretch_swap,(strong_clock a).advance,stretch_assoc]
  exact refl _

theorem rate_expand {α β : N M} (a : stretch α p ≤ stretch β k) (j : N M) :
    stretch (stretch α j) p ≤ stretch β (plus k j) := by
  rw [stretch_swap,stretch_assoc]
  exact stretch_mono _ a

theorem persist_step {α β γ δ : N M}
    (t : stretch (distance α β) (S p) ≤ B)
    (u : stretch (distance α γ) (S (S p)) ≤ B)
    (v : stretch (distance β δ) (S (S p)) ≤ B) :
    stretch (distance γ δ) p ≤ B := by
  rw [distance_symm] at u
  have e := chain_error (refl (distance β δ)) (refl (distance α β))
  have w := chain_error e (refl (distance γ α))
  apply ll (stretch_mono _ w)
  rw [comm (distance β δ),add_assoc]
  exact half_add t (half_add v u)

theorem good_finer (a : GridDef H) (v : Gentle H x r h z d n (S p) k)
    (u : NearValue H x r h z d n (S (S p)) k)
    (w : NearValue H x r h z (S d) n (S (S p)) k) (e : k ≤ j) :
    Gentle H x r h z d n p j := by
  have y := recode_below (depth_le e) v
  unfold change recode at y
  rw [stretch_dist,stretch_swap (value H d n k x r h z)] at y
  apply persist_step y (w _ e)
  have l := rate_expand (u _ e) (width (strong H) d)
  rw [stretch_dist,←(strong_clock a).advance] at l
  exact l

theorem small_step (a : GridTables T row) (v : Along T row h z)
    (t : ¬Later fun k => diffCut (grid T row) d h n (S p) k z) (x r : Real M) :
    Later (Gentle (grid T row) x r h z d n p) := by
  obtain ⟨l,b⟩ := (value_cauchy a v x r d n (S (S p))).both
    (value_cauchy a v x r (S d) n (S (S p)))
  obtain ⟨k,e,w⟩ := find_small t l
  exact ⟨k,fun _ j => good_finer a.terms (gentle_grid a.terms w x r) (b _ e).1 (b _ e).2 j⟩

end MartinLR.Recovery.Hidden
