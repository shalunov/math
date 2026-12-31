import MartinLR.Recovery.PairedCut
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

/-- Use numerical cutoffs at each grid, with one bit of slack for
transferring non-persistence across grids. -/
def Excess (H : N M → Real M → N M → Fn M) (d : N M) (h : Real M)
    (n p : N M) (z : Real M) :=
  HighStart H d h n (S (S p)) z ∨ HighTail H d h n (S (S (S (S p)))) z

def startDepth (p j : N M) := plus (S (S (S (S p)))) (S (S (S (S j))))

theorem excess_price (ad : AD M) (a : GridDef H) (b : FiniteControl H h)
    (u : ∀ m, d ≤ m → Controlled H m h) (t : startDepth p j ≤ d) :
    Later fun n => Thin (Excess H d h n p) j :=
  (highStart_price ad a d (b d) (S (S p)) (S j)).map fun n v =>
    v.either (highTail_price ad a n u t)

theorem matched_excess (ad : AD M) (a : GridDef H)
    (b : Triangle.Strip i r) (c : Triangle.Strip i s) (l : MartinLof x s) (e : r ≠ s) :
    ∃ D, ∀ p j d, startDepth p (plus D j) ≤ d → ∀ h, FiniteControl H h →
      (∀ m, d ≤ m → Controlled H m h) → Later fun n =>
        ∀ k g, Triangle.Matches s k g → Thin (Triangle.Trial r k g (Excess H d h n p)) j := by
  obtain ⟨D,v⟩ := Triangle.uniform_separation ad b c l e
  refine ⟨D,fun p j d t h f u => (excess_price ad a f u t).map ?_⟩
  exact fun _ m => v _ _ m

end MartinLR.Recovery.Hidden
