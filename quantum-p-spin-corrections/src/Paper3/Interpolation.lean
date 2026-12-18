module

public import Paper3.Cancellation
@[expose] public section

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace Paper3.Interp
variable {Ω ι : Type} [MeasurableSpace Ω]
variable [Fintype ι] {A : ι → Ω → ℝ}
variable (μ : Measure Ω) [IsFiniteMeasure μ]

def freeEnergy (A : ι → Ω → ℝ) (c : ι → ℝ) :=
  ∫ g, Real.log (Z μ (Y A c g)) ∂Conc.product ι

theorem free_deriv (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i))
    {c d : ℝ → ι → ℝ} (h : Track c d) (u : ℝ) :
    HasDerivAt (fun v => freeEnergy μ A (c v))
      (-(∫ g, ∑ i, off μ A (c u) (d u) i g ∂Conc.product ι)) u := by
  choose k _ hk using fun i => (hA i).bd
  obtain ⟨hi,he⟩ := cancellation μ hm hA (c u) (d u)
  rw [← he]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=Conc.product ι)
    (F:=fun v g => Real.log (Z μ (Y A (c v) g)))
    (F':=fun v g => E μ (Y A (c v) g) (slope A (c v) (d v) g))
    (bound:=guard k) (s:=Set.univ) univ_mem
    (Eventually.of_forall fun v => (Z_meas μ hA (c v)).log.aestronglyMeasurable)
    (logZ_int μ hm hA (h.bd u)) hi.aestronglyMeasurable
    (ae_of_all _ fun g v _ => ?_) (guard_int k)
    (ae_of_all _ fun g v _ => derivative_log μ hm (track_reg hA h g) v)).2
  rw [Real.norm_eq_abs]
  exact E_bd μ hm (Y_B hA _ _) (form_B hA _ _ _) (slope_bd hk (h.bd v) (h.db v) g)

theorem free_mono (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i))
    {c d : ℝ → ι → ℝ} (h : Track c d) {s t : ℝ} (hst : s ≤ t)
    (hs : ∀ u ∈ Set.Icc s t, ∀ w v, ∑ i, d u i*c u i*(A i w*A i v) ≤ 0) :
    freeEnergy μ A (c s) ≤ freeEnergy μ A (c t) := by
  have hd := free_deriv μ hm hA h
  have m : MonotoneOn (fun x => freeEnergy μ A (c x)) (Set.Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
    · exact fun u _ => (hd u).continuousAt.continuousWithinAt
    · exact fun u _ => (hd u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hd u).deriv]
      exact neg_nonneg.mpr (integral_nonpos fun g =>
        off_sign μ hm hA _ _ (hs u (interior_subset hu)) g)
  exact m (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
end Paper3.Interp
