import MartinLR.Histogram
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Distribution
open Classical Computes RR.Internal.Chart RR.Internal.Consumer
open FirstJump.Internal.Shifted (Refines present)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}} {b B m r s t v x y E : Real M} {d e g i j n q w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z U : Γ → Real M} {I J K : Γ → N M}
variable {f a : Fn M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open RR.Internal.Cubical RR.Internal.Rounding
open FirstJump.Internal.Shifted (BiRegion bracketTable cutAt cutAt_spec brackets_recovered)

open FirstJump.Internal.Shifted (tables bracketTableD)

open Hyp
variable {K₀ : Real M} {v₀ : Full K₀}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}


open FirstJump.Internal.Shifted (join_window)

variable {P : Real M} {J₀ : Weighted.Catalog x}

open Weighted (Process Ordering outcome leafOrder labeled projected scaledHist)

variable {A : N M} {c : Coins A}


theorem Data.histogram (h : Data F v₀ E i u β Δ)
    (b : Weighted.Piece P x y J₀ j q (reports β Δ x m e))
    (a : ∀ r, Nearby E β Δ x m P e n l r) (z : l ≤ k) (v : l ≤ c.width)
    (p g d : N M) (r : Real M) :
    scaledHist c (Reading.leftIn P c.width) (leafOrder (reports β Δ x m e) c.width n) d r p g ≤
      plus (projected c (vertex Δ x m e n k p c.width) d r g) A := by
  let G := leafOrder (reports β Δ x m e) c.width n
  have f₀ : Measured G := fun w => b.code (Num.const n) (sampleD (cylD w (Num.const _)))
  have f₁ : Energy.Scalar (Weighted.outcome (Reading.leftIn P c.width) G) :=
    Weighted.outcomeD (Reading.leftR _ _) f₀
  have f₂ : Energy.Scalar (vertex Δ x m e n k p c.width) := h.vertex_scalar _ _ _ _ _ _ _
  exact hist_bound (G:=Weighted.outcome (Reading.leftIn P c.width) G g)
    (H:=vertex Δ x m e n k p c.width g) c p d r (Energy.Scalar.row f₁ g)
    (Energy.Scalar.row f₂ g) (h.observed a z v p g)

theorem error_charge (c : Coins A) (v : ev (eight l) ≤ pow p) :
    ev (eight (sigma l (fun _ => A))) ≤ pow (plus p c.width) := by
  rw [Weighted.times_size c,←power_left]
  change ev (eight (Lottery.times l A)) ≤ _
  have t := left_mono A v
  rw [Shift.times_comm A, Shift.times_comm A (pow p)] at t
  unfold eight ev at t ⊢
  simpa only [Lottery.add_times] using t

/-- Uniformly through a finite horizon and at every conditioning level.
Each ordering is charged at most one unit per terminal sample. -/
theorem Data.empirical (h : Data F v₀ E i u β Δ)
    (b : Weighted.Piece P x y J₀ j q (reports β Δ x m e)) (t : N M) :
    ∃ l, ∀ n, n < t → ∀ {A : N M} (c : Coins A), l ≤ c.width →
      ∀ k p, l ≤ k → ev (eight (orderLimit n)) ≤ pow p →
        Weighted.Terminal c (vertex Δ x m e n k p c.width) n (orderLimit n) p ∧
        ev (eight (sigma (orderLimit n) (fun _ => A))) ≤ pow (plus p c.width) ∧
        ∀ d r g, scaledHist c (Reading.leftIn P c.width)
          (leafOrder (reports β Δ x m e) c.width n) d r p g ≤
            plus (projected c (vertex Δ x m e n k p c.width) d r g) A := by
  obtain ⟨l,v⟩ := h.uniform_horizon b t
  exact ⟨l,fun n j _ c u k p w q => ⟨h.terminal _ _ _ _ _ _ c,error_charge c q,
    fun d r g => h.histogram b (v n j) w u p g d r⟩⟩

end MartinLR.Distribution
