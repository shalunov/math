module
public import SKCloneDynamicApproximation
public import SKCloneDynamicMassOne
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

variable {n : ℕ} {R : Type} [Fintype R]

theorem clone_positive_residual_cutoff_sequence (A : Kern) :
    ∃ (r : ℕ→ℕ) (u : ∀ j,Fin (r j)→ClockVector),
      (∀ j,Orthonormal ℝ (u j) ∧ cloneClockOne∈Submodule.span ℝ (Set.range (u j))) ∧
      Tendsto (fun j=>cloneDynamicFiniteKernel (u j) A) atTop (𝓝 A) := by
  choose r u hu hc ha using fun j : ℕ=>clone_dynamic_clock_strong_approx A
    (ε:=((j:ℝ)+1)⁻¹) (by positivity)
  refine ⟨r,u,fun j=>⟨hu j,hc j⟩,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g:=fun j : ℕ=>((j:ℝ)+1)⁻¹) (fun _=>dist_nonneg) (fun j=>?_ ) ?_
  · rw [dist_eq_norm']
    exact (ha j).le
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

def cloneResidualPotential (β : ℝ) (A : Kern) (x : R→History n) :=
  (β^2/2)*∑ a,localMark β A (x a)

def cloneCutoffError (n d : ℕ) (β : ℝ) (A B : Kern) :=
  (n:ℝ)*(β^2/2)*(d:ℝ)*‖A-B‖

theorem clone_residual_potential_tame (β : ℝ) (A : Kern) :
    Tame (cloneResidualPotential (R:=R) (n:=n) β A) :=
  tame_mul (tame_const (β^2/2)) (tame_sum fun a=>
    pair_tame (local_tilt_tame β A n) (measurable_pi_apply a))

/-- Exact deterministic error bound for replacing only the residual
    dynamic diagonal operator. After division by n this is uniform
    in volume, every original path, disorder and bounded test. -/
theorem clone_residual_cutoff_pointwise (β : ℝ) (A B : Kern) (x : R→History n) :
    |cloneResidualPotential β A x-cloneResidualPotential β B x| ≤
      cloneCutoffError n (Fintype.card R) β A B := by
  have h (p : History n) : localMark β A p-localMark β B p=localMark β (A-B) p := by
    simp only [localMark,inner_sub_left,mul_sub]
  unfold cloneResidualPotential cloneCutoffError
  rw [← mul_sub,← Finset.sum_sub_distrib]
  simp_rw [h,localMark,← Finset.mul_sum]
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤β^2/2),abs_mul,Nat.abs_cast]
  have e : |∑ a,inner ℝ (A-B) (Qblock β (x a))| ≤ (Fintype.card R:ℝ)*‖A-B‖ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : R,‖A-B‖ := Finset.sum_le_sum fun a _=>
        (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_right (norm_nonneg _) (cross_unit ..))
      _ = _ := by simp [nsmul_eq_mul]
  exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by positivity))
    (show 0≤β^2/2 by positivity))).trans_eq (by ring)

/-- The original *unchanged* physical Hilbert ball is admissible
    for the projected terminal Mark with only the known ε+δ
    covariance error. No minimum probability is assumed for an
    alternative or smaller window. -/
theorem clone_actual_group_window_transfer {d : ℕ} (β s T ε : ℝ) (P A B : Kern)
    {x : Fin d→History n}
    (hx : x∈cloneExactGroupWindow β (cloneGroupTerminal d P (T • P+A) s) ε)
    (ab : Fin d×Fin d) :
    ‖cloneCrossBlocks β x x ab-cloneGroupTerminal d P (T • P+B) s ab‖ ≤ ε+‖A-B‖ := by
  have hu := (hx ab).le
  let D := cloneGroupTerminal d P (T • P+A) s ab
  let E := cloneGroupTerminal d P (T • P+B) s ab
  have hDE : ‖D-E‖≤‖A-B‖ := by
    by_cases h : ab.1=ab.2
    · simp only [D,E,cloneGroupTerminal,h,if_true]
      rw [show T • P+A-(T • P+B)=A-B by abel]
    · simp [D,E,cloneGroupTerminal,h]
  rw [show cloneCrossBlocks β x x ab-E = (cloneCrossBlocks β x x ab-D)+(D-E) by abel]
  exact (norm_add_le _ _).trans (add_le_add hu hDE)


section Measure
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem clone_log_expo_le_shift {f g : Ω→ℝ} (hf : Tame f) (hg : Tame g) (e : ℝ)
    (hfg : ∀ x,f x≤g x+e) :
    Real.log (expoZ μ f)≤Real.log (expoZ μ g)+e := by
  calc
    _ ≤ Real.log (Real.exp e*expoZ μ g) := by
      apply Real.log_le_log (expo_pos hf)
      unfold expoZ
      rw [← integral_const_mul]
      refine integral_mono (tame_int (tame_exp hf))
        ((tame_int (tame_exp hg)).const_mul _) fun x=>?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr ((hfg x).trans_eq (add_comm ..))
    _ = _ := by rw [Real.log_mul (Real.exp_pos _).ne' (expo_pos hg).ne',Real.log_exp,add_comm]

/-- Uniform endpoint log-pressure stability after the exact
    physical mass-one Gaussian integration. The same prior and
    all unchanged marks/tests are kept (it works on the actual
    constrained original law as well as for the raw free law). -/
theorem clone_residual_cutoff_log (β : ℝ) (A B : Kern) (X : Ω→R→History n)
    (hX : Measurable X) (b : Ω→ℝ) (hb : Tame b) :
    |Real.log (expoZ μ (fun x=>b x+cloneResidualPotential β A (X x)))-
      Real.log (expoZ μ (fun x=>b x+cloneResidualPotential β B (X x)))| ≤
      cloneCutoffError n (Fintype.card R) β A B := by
  let f := fun x=>b x+cloneResidualPotential β A (X x)
  let g := fun x=>b x+cloneResidualPotential β B (X x)
  let e := cloneCutoffError n (Fintype.card R) β A B
  have hf : Tame f := tame_add hb (pair_tame (clone_residual_potential_tame β A) hX)
  have hg : Tame g := tame_add hb (pair_tame (clone_residual_potential_tame β B) hX)
  have hh (x : Ω) := abs_le.mp (clone_residual_cutoff_pointwise β A B (X x))
  have hft : Real.log (expoZ μ f)≤Real.log (expoZ μ g)+e :=
    clone_log_expo_le_shift hf hg e (fun x=>by dsimp [f,g,e]; linarith only [(hh x).2])
  have hgt : Real.log (expoZ μ g)≤Real.log (expoZ μ f)+e :=
    clone_log_expo_le_shift hg hf e (fun x=>by dsimp [f,g,e]; linarith only [(hh x).1])
  change |Real.log (expoZ μ f)-Real.log (expoZ μ g)|≤e
  exact abs_le.mpr ⟨by linarith only [hgt],by linarith only [hft]⟩

end Measure
end SK
end
end
#print axioms SK.clone_positive_residual_cutoff_sequence
#print axioms SK.clone_residual_cutoff_log

#print axioms SK.clone_actual_group_window_transfer
