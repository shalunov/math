module
public import SKClockRailPressure
public import SKCapLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro Set Finset ProbabilityTheory
open scoped ENNReal Classical
namespace SK
namespace ProjectedOverlap

private theorem one_sq_le_cosh (x : ℝ) : 1+x^2/2≤Real.cosh x := by
  have h := (Real.hasSum_cosh x).summable.sum_le_tsum ({0,1}:Finset ℕ) (fun i _=>div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _))
  rw [(Real.hasSum_cosh x).tsum_eq] at h
  norm_num [Finset.sum_insert,Finset.sum_singleton,Nat.factorial] at h
  exact h

private theorem tame_scale_var_of_MGF {P : Type} [MeasurableSpace P]
    (ν : Measure P) [IsProbabilityMeasure ν] {g : P→ℝ} (hg : Tame g) {a : ℝ}
    (h : ∀ t : ℝ,(∫ x,Real.exp (t*g x) ∂ν)≤Real.exp (a/2*t^2)) :
    (∫ x,g x^2 ∂ν)≤a := by
  let m := ∫ x,g x^2 ∂ν
  have hbase : ∀ t : ℝ,1+t^2/2*m ≤ Real.exp (a/2*t^2) := by
    intro t
    have hs : Tame (fun x=>g x^2) := by
      simpa only [pow_two] using tame_mul hg hg
    have h₁ := tame_int (tame_exp (tame_mul (tame_const t) hg)) (μ:=ν)
    have h₂ := tame_int (tame_exp (tame_mul (tame_const (-t)) hg)) (μ:=ν)
    have he (z : P) : Real.cosh (t*g z) =
        (Real.exp (t*g z)+Real.exp ((-t)*g z))/2 := by
      rw [Real.cosh_eq,neg_mul]
    have hi : (∫ z,1+(t^2/2)*(g z^2) ∂ν)
        ≤ ∫ z,(Real.exp (t*g z)+Real.exp ((-t)*g z))/2 ∂ν := by
      apply integral_mono ((integrable_const _).add ((tame_int hs).const_mul _))
        ((h₁.add h₂).div_const _)
      intro z
      change 1+(t^2/2)*g z^2 ≤ (Real.exp (t*g z)+Real.exp ((-t)*g z))/2
      rw [← he]
      calc
        1+t^2/2*g z^2 = 1+(t*g z)^2/2 := by ring
        _ ≤ _ := one_sq_le_cosh (t*g z)
    rw [integral_add (integrable_const _) ((tame_int hs).const_mul _),integral_const,
      probReal_univ,one_smul,integral_const_mul,integral_div,integral_add h₁ h₂] at hi
    have hneg := h (-t)
    rw [neg_sq] at hneg
    exact hi.trans (by linarith only [h t,hneg])
  have hder : HasDerivAt (fun u : ℝ=>Real.exp ((a/2)*u)) (a/2) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul (a/2)).exp)
  have hlim : Tendsto (fun u : ℝ=>(Real.exp ((a/2)*u)-1)/u) (𝓝[>] 0) (𝓝 (a/2)) := by
    simpa [smul_eq_mul,div_eq_inv_mul] using hder.tendsto_slope_zero_right
  have hhalf : m/2≤a/2 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with u hu
    have hu' : 0<u := hu
    have hsq := Real.sq_sqrt hu'.le
    have hn := hbase (Real.sqrt u)
    rw [hsq] at hn
    apply (le_div_iff₀ hu').mpr
    nlinarith only [hn]
  linarith only [hhalf]

private theorem spinVector_inner_tame (f : ClockVector) :
    Tame (fun x=>inner ℝ f (spinVector x)) := by
  refine ⟨(measurable_pi_apply ()).comp (railFeature_meas (fun _ : Unit=>f)),‖f‖,?_⟩
  intro x
  simpa [spinVector_unit] using abs_real_inner_le_norm f (spinVector x)

/-- The usual signed linear MGF bound already implies the exact
population second moment cap used by the projected crop. -/
theorem rail_MGF_second {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) (K : Kern) {d : ℝ}
    (h : ∀ f : ClockVector,(∫ x,Real.exp (inner ℝ f (spinVector x)) ∂markedSite Γ β K)
      ≤Real.exp (d/2*‖f‖^2)) (f : ClockVector) :
    (∫ x,(inner ℝ f (spinVector x))^2 ∂markedSite Γ β K)≤d*‖f‖^2 := by
  have := markedSite_prob hg hb K
  apply tame_scale_var_of_MGF _ (spinVector_inner_tame f)
  intro t
  have ht := h (t • f)
  simp only [real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at ht
  exact ht.trans_eq (congrArg Real.exp (by ring))

/-- A signed sub-Gaussian bound on the actual normalized one-spin
ring, with βd<1, suffices for exact F(K)=ringFree(Γ,β,K). No separate
variance, replica, crop, or finite-frame premise is required. -/
theorem physical_corrected_eq_ring_of_MGF {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) {d : ℝ} (hd : 0≤d) (hs : β*d<1)
    (h : ∀ f : ClockVector,(∫ x,Real.exp (inner ℝ f (spinVector x)) ∂markedSite Γ β K)
      ≤Real.exp (d/2*‖f‖^2)) :
    physicalF Γ β K = ringFree Γ β K := by
  apply corrected_limit_of_rail_MGF hg hb (physicalF_exact hg hb) K hd _ h
    (rail_MGF_second hg hb K h)
  rw [← mul_pow]
  nlinarith only [mul_nonneg hb.le hd,hs,sq_nonneg (β*d),mul_pos (sub_pos.mpr hs) (by positivity : 0<1+β*d)]

/-- At a genuine unmarked physical maximizer the same bound gives
the exact Pass8 ring-state endpoint, with no selected-cascade
assumption. Canonical trials not known to maximize cannot be
substituted for this optimizer. -/
theorem unmarked_state_of_rail_MGF {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) {D : Kern}
    (hD : D∈optimizerSet β (physicalF Γ β) 0) {d : ℝ} (hd : 0≤d) (hs : β*d<1)
    (h : ∀ f : ClockVector,
      (∫ x,Real.exp (inner ℝ f (spinVector x)) ∂markedSite Γ β (shiftedMark (β^2/4) 0 D))
      ≤Real.exp (d/2*‖f‖^2)) :
    physicalF Γ β (ringField β 1 D) = ringFree Γ β (ringField β 1 D) ∧ ringState Γ β 1 D := by
  apply unmarked_state hg hb hD
  exact sub_nonpos.mpr (physical_corrected_eq_ring_of_MGF hg hb _ hd hs h).ge

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.rail_MGF_second
#print axioms SK.ProjectedOverlap.physical_corrected_eq_ring_of_MGF
#print axioms SK.ProjectedOverlap.unmarked_state_of_rail_MGF
