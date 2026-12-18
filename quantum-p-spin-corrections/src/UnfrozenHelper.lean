module

public import TwoFlipCube
public import PhysicalMinority

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology
namespace Paper3.UnfrozenTwoFlip

theorem cube_clock_support (L : ℝ) :
    ∀ᵐ u ∂Paper3.cube L 1, ∀ i, u i ∈ Icc 0 L := by
  let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) L)
  have hs : ∀ᵐ x ∂μ, x ∈ Icc 0 L := ae_restrict_mem measurableSet_Icc
  change ∀ᵐ u ∂Measure.pi (fun _ : Fin 2 => μ), ∀ i, u i ∈ Icc 0 L
  rw [ae_all_iff]
  exact fun i => (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin 2 => μ) (i:=i)).eventually hs

/-- Fixed initial sign, with exact two-jump weight Γ²/2! on the unordered cube.
    The integrand is the actual path's folded occupation, not an external variable. -/
theorem actual_minority_mass {p L : ℝ} (hp : 0<p) (hL : 0<L) (G : ℝ) (b : Bool) :
  (G^2/2) * (∫ u, Real.exp (-(p*L) * minority L b (Paper3.encode 1 b u)) ∂Paper3.cube L 1) =
    activeMass p L G := by
  rw [← actual_cube_active hp hL G]
  congr 1
  apply integral_congr_ae
  filter_upwards [cube_clock_support L] with u hu
  rw [actual_twoClock_minority u b hu]

/-- The two physically normalized orientations combined, including the unit static mass,
    have precisely this partition function, without using any 4+-jump estimates. -/
theorem staticTwo_clock_sum {p L : ℝ} (hp : 0<p) (hL : 0<L) (G : ℝ) :
  1 + (G^2/4) * (∫ u, Real.exp (-(p*L)*minority L false (Paper3.encode 1 false u)) ∂Paper3.cube L 1) +
      (G^2/4) * (∫ u, Real.exp (-(p*L)*minority L true (Paper3.encode 1 true u)) ∂Paper3.cube L 1) =
  1 + activeMass p L G := by
  linarith [actual_minority_mass hp hL G false, actual_minority_mass hp hL G true]

end Paper3.UnfrozenTwoFlip
