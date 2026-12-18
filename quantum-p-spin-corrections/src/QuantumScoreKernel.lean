module

public import Physical
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace FiniteOrderHelper.FreeQuantum

noncomputable def kzero (β Γ : ℝ) : ℝ :=
  (1-1/Real.cosh (β*Γ))/β

lemma c_pos (β Γ r : ℝ) : 0 < c β Γ r :=
  div_pos (Real.cosh_pos _) (Real.cosh_pos _)

lemma c_zero (β Γ : ℝ) : c β Γ 0 = 1 := by
  simp [c,mul_comm Γ β,(Real.cosh_pos _).ne']

lemma c_mid (β Γ : ℝ) : c β Γ (β/2) = 1/Real.cosh (β*Γ) := by
  simp [c, show β-2*(β/2)=0 by ring]

lemma deriv_c_zero (β Γ : ℝ) : HasDerivAt (c β Γ) (-2*κ β Γ) 0 := by
  have h := deriv_c β Γ 0
  have hs : s β Γ 0=Real.tanh (β*Γ) := by simp [s,Real.tanh_eq_sinh_div_cosh,mul_comm Γ β]
  rw [hs] at h
  convert h using 1 <;> unfold κ <;> ring

lemma kzero_pos {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) : 0<kzero β Γ := by
  unfold kzero
  apply div_pos _ hβ
  apply sub_pos.2
  rw [div_lt_one (Real.cosh_pos _)]
  exact Real.one_lt_cosh.2 (mul_pos hβ hΓ).ne'

lemma kappa_pos {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) : 0<κ β Γ := by
  unfold κ
  rw [Real.tanh_eq_sinh_div_cosh]
  exact mul_pos hΓ (div_pos (Real.sinh_pos_iff.2 (mul_pos hβ hΓ)) (Real.cosh_pos _))

lemma c_convex (β Γ : ℝ) : ConvexOn ℝ univ (c β Γ) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => -2*Γ*s β Γ x)
     (f'' := fun x => (-2*Γ)^2*c β Γ x) convex_univ ?_ ?_ ?_ ?_
  · exact (continuous_iff_continuousAt.mpr (fun x => (deriv_c β Γ x).continuousAt)).continuousOn
  · exact fun x _ => (deriv_c β Γ x).hasDerivWithinAt
  · intro x _
    have h := (deriv_s β Γ x).const_mul (-2*Γ)
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  · intro x _
    exact mul_nonneg (sq_nonneg _) (c_pos β Γ x).le

/-- Exact chord and tangent mismatches on the original shorter circle.
The same coefficient kzero is the source's positive uniform chord slope. -/
theorem c_mismatch_slopes {β Γ r : ℝ} (hβ : 0<β) (hΓ : 0<Γ) (hr : r ∈ Icc 0 (β/2)) :
    kzero β Γ*r ≤ (1-c β Γ r)/2 ∧ (1-c β Γ r)/2 ≤ κ β Γ*r := by
  constructor
  · let t := 2*r/β
    have ht : 0≤t := div_nonneg (mul_nonneg (by norm_num) hr.1) hβ.le
    have ht1 : t≤1 := by dsimp [t]; rw [div_le_one hβ]; linarith [hr.2]
    have h := (c_convex β Γ).2 (mem_univ (0:ℝ)) (mem_univ (β/2))
      (sub_nonneg.2 ht1) ht (sub_add_cancel 1 t)
    have h0 : (1-t) • (0:ℝ) + t • (β/2) = r := by
      simp only [smul_eq_mul,mul_zero,zero_add,t]
      field_simp [hβ.ne']
      <;> ring
    rw [h0,c_zero,c_mid,smul_eq_mul,smul_eq_mul,mul_one] at h
    unfold kzero
    have he : (1-t)+t*(1/Real.cosh (β*Γ)) =
        1-2*(((1-1/Real.cosh (β*Γ))/β)*r) := by dsimp [t]; ring
    rw [he] at h
    linarith only [h]
  · rcases eq_or_lt_of_le hr.1 with rfl|hr0
    · simp [c_zero]
    have h := (c_convex β Γ).le_slope_of_hasDerivAt
      (mem_univ (0:ℝ)) (mem_univ r) hr0 (deriv_c_zero β Γ)
    rw [slope_def_field,c_zero,sub_zero] at h
    have H := (le_div_iff₀ hr0).1 h
    linarith only [H]

theorem c_exp_upper {β Γ r : ℝ} (hβ : 0<β) (hΓ : 0<Γ) (hr : r ∈ Icc 0 (β/2)) :
    c β Γ r ≤ Real.exp (-(2*kzero β Γ*r)) := by
  have h := Real.add_one_le_exp (-(2*kzero β Γ*r))
  linarith only [(c_mismatch_slopes hβ hΓ hr).1,h]

lemma score_log_slope (β Γ : ℝ) :
    Tendsto (fun r => Real.log (c β Γ r) / r) (𝓝[>] (0:ℝ)) (𝓝 (-2*κ β Γ)) := by
  have h := (deriv_c_zero β Γ).log (c_pos β Γ 0).ne'
  rw [c_zero,div_one] at h
  have hlimit := h.tendsto_slope.mono_left
    (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ ({0} : Set ℝ)ᶜ from
      fun x hx => show x ≠ 0 from ne_of_gt hx))
  refine hlimit.congr' (Eventually.of_forall ?_)
  intro r
  simp [slope_def_field,c_zero]

private lemma reciprocal_pos_tendsto (x : ℝ) (hx : 0<x) :
    Tendsto (fun p : ℕ => x/(p:ℝ)) atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat x,?_⟩
  filter_upwards [eventually_ge_atTop 1] with p hp
  exact div_pos hx (by exact_mod_cast (by omega : 0<p))

/-- Pointwise kernel limit in the exact source indexing p−1. -/
theorem scaled_c_power (β Γ x : ℝ) (hx : 0<x) :
    Tendsto (fun p : ℕ => (c β Γ (x/(p:ℝ)))^(p-1)) atTop
      (𝓝 (Real.exp (-2*κ β Γ*x))) := by
  have h1 := (score_log_slope β Γ).comp (reciprocal_pos_tendsto x hx)
  have h2 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_sub 1
  have h := Real.continuous_exp.continuousAt.tendsto.comp ((h2.mul h1).const_mul x)
  have hxlim : x*((1-0)*(-2*κ β Γ))=-2*κ β Γ*x := by ring
  rw [hxlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast (by omega : p≠0)
  have he : x * ((1-1/(p:ℝ))*(Real.log (c β Γ (x/(p:ℝ)))/(x/(p:ℝ)))) =
      ((p-1:ℕ):ℝ)*Real.log (c β Γ (x/(p:ℝ))) := by
    rw [Nat.cast_sub hp]
    norm_num
    field_simp [hp0,hx.ne']
    <;> ring
  change Real.exp (x * ((1-1/(p:ℝ))*(Real.log (c β Γ (x/(p:ℝ)))/(x/(p:ℝ))))) = _
  rw [he,Real.exp_nat_mul,Real.exp_log (c_pos _ _ _)]

end FiniteOrderHelper.FreeQuantum
#print axioms FiniteOrderHelper.FreeQuantum.c_mismatch_slopes
#print axioms FiniteOrderHelper.FreeQuantum.scaled_c_power
