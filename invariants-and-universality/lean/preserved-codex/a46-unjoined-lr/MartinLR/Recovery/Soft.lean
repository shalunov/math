import MartinLR.Recovery.SmoothPrice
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

theorem startGrid_price (a : GridDef H)
    (l : stretch (term H y h n k) (plus p j) ≤ pow (unitDepth k)) :
    Thin (startCut H y h n p k) j := by
  let q := depth k
  let f := fiberWeights k h (H n y q)
  have e : stretch (accum f (pow q)) (plus p j) ≤ stretch (pow q) q := by
    apply ll (stretch_mono _ (fiber_count (coord_in a n y q) k h))
    rw [stretch_swap]
    apply ll (stretch_mono k l)
    rw [scaled_pow,units_vertex]
    exact refl _
  apply (markov (fiber_in (coord_in a n y q) k h) e).sub
  intro z t
  rw [Over,fiberWeights,lift_address]
  exact t

def softBudget (p j : N M) := plus (S p) (S (S j))
def Soft (H : N M → Real M → N M → Fn M) (y h U : Real M)
    (b n p j l : N M) :=
  ∀ s, Kept U b s → Agree h s l →
    Thin (fun z => Later fun k => startCut H y s n p k z) j

theorem soft_price (ad : AD M) (a : GridTables T row) (v : Kept U i h)
    (u : Smooth (T y) (Kept U i))
    (b : Low (grid T row) y h (softBudget p j) n) :
    Later (Soft (grid T row) y h U i n p j) := by
  obtain ⟨l,w⟩ := smooth_price (a.valid y) u v (row n) (S p) (S (S j))
  refine ⟨l,fun t e s z c => ?_⟩
  obtain ⟨m,q⟩ := w s z (c.mono e)
  apply liminf_price ad (F:=startCut (grid T row) y s n p)
    (fun k x => startCutD a.terms (RV.const _) _ (Num.const _) (Num.const _) k x)
  intro r
  obtain ⟨k,g,d⟩ := b (plus m r)
  have f := startGrid_price (p:=S p) (j:=S (S j)) a.terms d
  refine ⟨k,ll (leQ ..) g,(f.either (q _ (ll (ll (leP ..) g) (before_depth k)))).sub ?_⟩
  intro x h₀
  apply Classical.byContradiction
  intro z₀
  unfold startCut cutIndex at h₀ z₀
  rw [grid_value] at h₀ z₀
  have b := (total _ _).resolve_right (not_or.mp z₀).1
  have c := (total _ _).resolve_right (not_or.mp z₀).2
  rw [distance_symm] at c
  exact nlt (ll (stretch_mono _ (to_distance _ _)) (half_add b c)) h₀

end MartinLR.Recovery.Hidden
