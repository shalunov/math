module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import SKCloneBridgeDominatedEndpointLimit
public import SKGaussLaplaceSlope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK

set_option maxHeartbeats 1700000 in
/-- Domination by a common finite measure upgrades narrow convergence
to every continuous function integrable against that measure. This
is also valid along a cofinal ultrafilter: Lebesgue convergence is
applied only to the countable real truncation parameter. -/
theorem clone_bridge_weak_integral_of_dominated {F : Filter ℕ}
    {μ : ℕ→FiniteMeasure ℝ} {ν base : FiniteMeasure ℝ}
    (hμ : ∀ᶠ n in F,(μ n).toMeasure≤base.toMeasure)
    (hν : ν.toMeasure≤base.toMeasure) (hW : Tendsto μ F (𝓝 ν))
    {f : ℝ→ℝ} (hf : Continuous f) (hi : Integrable f base.toMeasure) :
    Tendsto (fun n=>∫ x,f x ∂(μ n).toMeasure) F (𝓝 (∫ x,f x ∂ν.toMeasure)) := by
  let clamp (r : ℕ) (x : ℝ) := max (-(r:ℝ)) (min (r:ℝ) (f x))
  have hc (r : ℕ) : Continuous (clamp r) := continuous_const.max (continuous_const.min hf)
  have hcl (r : ℕ) (x : ℝ) : |clamp r x|≤r := abs_le.mpr
    ⟨le_max_left _ _,max_le (neg_le_self (Nat.cast_nonneg _)) (min_le_left _ _)⟩
  let B (r : ℕ) : ℝ→ᵇℝ := BoundedContinuousFunction.mkOfBound
    ⟨clamp r,hc r⟩ (2*(r:ℝ)) (fun x y=>by
      rw [Real.dist_eq]
      change |clamp r x-clamp r y|≤2*(r:ℝ)
      have := (abs_sub _ _).trans (add_le_add (hcl r x) (hcl r y))
      simpa only [two_mul] using this)
  have hWeak (r : ℕ) : Tendsto (fun n=>∫ x,clamp r x ∂(μ n).toMeasure) F
      (𝓝 (∫ x,clamp r x ∂ν.toMeasure)) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hW (B r)
  have hpt (r : ℕ) (x : ℝ) : |f x-clamp r x|≤|f x| := by
    unfold clamp
    by_cases h₁ : f x≤r
    · rw [min_eq_right h₁]
      by_cases h₂ : -(r:ℝ)≤f x
      · rw [max_eq_right h₂,sub_self,abs_zero]; exact abs_nonneg _
      · rw [max_eq_left (le_of_not_ge h₂),abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith only [Nat.cast_nonneg (α:=ℝ) r]
    · rw [min_eq_left (le_of_not_ge h₁),max_eq_right (neg_le_self (Nat.cast_nonneg _)),
        abs_of_nonneg (by linarith),abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) r])]
      linarith only [Nat.cast_nonneg (α:=ℝ) r]
  have hD (x : ℝ) : Tendsto (fun r=>|f x-clamp r x|) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |f x|] with r hr
    have h := abs_le.mp hr
    simp [clamp,min_eq_right h.2,max_eq_right h.1]
  have hE : Tendsto (fun r=>∫ x,|f x-clamp r x| ∂base.toMeasure) atTop (𝓝 0) := by
    simpa only [integral_zero,Pi.sub_apply] using
      (tendsto_integral_of_dominated_convergence (μ:=base.toMeasure) (f:=fun _=>0) (fun x=>|f x|)
        (fun r=>(hf.sub (hc r)).abs.aestronglyMeasurable) (by simpa only [Real.norm_eq_abs] using hi.norm)
        (fun r=>ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_abs]; exact hpt r x)
        (ae_of_all _ hD))
  have hb (r : ℕ) (δ : FiniteMeasure ℝ) (hd : δ.toMeasure≤base.toMeasure) :
      dist (∫ x,f x ∂δ.toMeasure) (∫ x,clamp r x ∂δ.toMeasure)≤
        ∫ x,|f x-clamp r x| ∂base.toMeasure := by
    have ht : Integrable (clamp r) δ.toMeasure :=
      (integrable_const (r:ℝ)).mono' ((hc r).aestronglyMeasurable)
        (ae_of_all _ fun x=>by rw [Real.norm_eq_abs]; exact hcl r x)
    have hd' := hi.mono_measure hd
    have ht' : Integrable (clamp r) base.toMeasure :=
      (integrable_const (r:ℝ)).mono' ((hc r).aestronglyMeasurable)
        (ae_of_all _ fun x=>by rw [Real.norm_eq_abs]; exact hcl r x)
    rw [Real.dist_eq,← integral_sub hd' ht,← Real.norm_eq_abs]
    calc
      _ ≤ ∫ x,‖f x-clamp r x‖ ∂δ.toMeasure := norm_integral_le_integral_norm _
      _ ≤ ∫ x,|f x-clamp r x| ∂base.toMeasure := by
        simp only [Real.norm_eq_abs]
        exact integral_mono_measure hd (ae_of_all _ fun _=>abs_nonneg _) ((hi.sub ht').abs)
  refine Metric.tendsto_nhds.2 (fun ε hε=>?_ )
  have e := hE.eventually (gt_mem_nhds (show 0<ε/3 by positivity))
  obtain ⟨r,hr⟩ := e.exists
  filter_upwards [hμ,Metric.tendsto_nhds.1 (hWeak r) (ε/3) (by positivity)]
    with n hn hd
  exact (dist_triangle4 _ (∫ x,clamp r x ∂(μ n).toMeasure)
    (∫ x,clamp r x ∂ν.toMeasure) _).trans_lt (by
      have e₁ := (hb r (μ n) hn).trans_lt hr
      have e₂ := (hb r ν hν).trans_lt hr
      rw [dist_comm] at e₂
      linarith only [e₁,e₂,hd])

end SK
end
end
#print axioms SK.clone_bridge_weak_integral_of_dominated
