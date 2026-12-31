import MartinLR.Recovery.Chain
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

def tally (H : N M → Real M → N M → Fn M) (d n q i l k : N M) :=
  accum (fun j => debt H (plus d j) n q i l) k

theorem position_le {c : Fn M} (a : Clock c) (h : i ≤ j) : pos c i ≤ pos c j := by
  rcases total i j with s|s
  · rcases total j i with t|t
    · rw [anti s t]
      exact refl _
    exact ll (leP ..) (a.past j i t)
  exact (nlt h s).elim

theorem telescope (a : GridDef H) (n q i : N M) (x r : Real M)
    (h : pos (strong H) (plus d k) ≤ l) :
    distance (stage H (plus d k) n q i x r l) (stage H d n q i x r l) ≤
      tally H d n q i l k := by
  let f := fun j => stage H (plus d j) n q i x r l
  let g := fun j => debt H (plus d j) n q i l
  let t := (Num.const d).add (Num.norm (V.root M))
  have e : Inside f := graph_exists (stageD a t n q i x r l)
  have b : Inside g := graph_exists (debtD a t n q i l)
  have c : ∀ j, j < k → distance (f (S j)) (f j) ≤ g j := by
    intro j v
    have m := ll (position_le (strong_clock a) (monoR d (Sle.mpr v))) h
    unfold f
    rw [ps] at m ⊢
    exact stage_step a n q i x r m
  have y := sum_chain e b c
  change distance _ (stage H (plus d 0) n q i x r l) ≤ _ at y
  rwa [p0] at y

end MartinLR.Recovery.Hidden
