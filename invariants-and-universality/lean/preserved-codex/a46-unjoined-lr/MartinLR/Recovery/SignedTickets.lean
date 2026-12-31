import MartinLR.Recovery.FixedFiber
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

theorem norm_shift (H : N M → Real M → N M → Fn M) (d k : N M) :
    stretch (pow (denom H d k)) k =
      stretch (pow (depth k)) (plus (depth k) (width (strong H) d)) := by
  rw [scaled_pow,units,stretch_assoc]
  rfl

def signedAt (H : N M → Real M → N M → Fn M) (d m k : N M) (h : Real M) :=
  fiberWeights k h (weights H d m (depth k))

theorem controlled_l1 (a : GridDef H) {h : Real M} (v : Controlled H d h) (m r : N M) :
    ∃ k, r ≤ k ∧ stretch (accum (signedAt H d m k h) (pow (depth k))) d ≤
      stretch (pow (depth k)) (plus (depth k) (width (strong H) d)) := by
  obtain ⟨k,e,u⟩ := v m r
  refine ⟨k,e,?_⟩
  apply ll (stretch_mono d (fiber_count (weights_in a d m (depth k)) k h))
  rw [stretch_swap,←norm_shift]
  exact stretch_mono _ u

/-- At every sufficiently late depth, all sufficiently separated
candidates incur the same price on a cofinal set of grid resolutions,
uniformly over all matching tables and their prefix lengths. -/
theorem signed_prices (ad : AD M) (a : GridDef H) (b : Triangle.Strip i r)
    (c : Triangle.Strip i s) (l : MartinLof x s) (e : r ≠ s) :
    ∃ D, ∀ j d, plus D j ≤ d → ∀ h, Controlled H d h →
      ∀ m r₀, ∃ k, r₀ ≤ k ∧ ∀ y g, Triangle.Matches s y g →
        Thin (Triangle.WeightedTrial r y g (signedAt H d m k h)
          (depth k) (plus (depth k) (width (strong H) d))) j := by
  obtain ⟨D,u⟩ := Triangle.weighted_separation ad b c l e
  refine ⟨D,fun j d t h v m r₀ => ?_⟩
  obtain ⟨k,w,p⟩ := controlled_l1 a v m r₀
  exact ⟨k,w,u _ _ _ _ (fiber_in (weights_in a _ _ _) _ _) (leP ..)
    (ll (scale_order _ t) p)⟩
end MartinLR.Recovery.Hidden
