module

public import Paper3.Marginal
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}
variable {E : Set (Paths n)}

theorem product_exp (μ : Measure Loop) [IsProbabilityMeasure μ] (f : Loop → ℝ) (n : ℕ) :
    (∫ w, Real.exp (total f w) ∂law μ n) = (∫ x, Real.exp (f x) ∂μ)^n := by
  simpa only [one_mul,Interp.Z] using indicator_bound (μ:=μ) f 1 n

theorem Cond.exp (a : Cond μ E h) (hf : B f) (b : ℝ)
    (hb : b ≤ ∫ x, h x * f x ∂μ) :
    (law μ n).real E * Real.exp (n*b) ≤ (∫ x, Real.exp (f x) ∂μ)^n := by
  rw [← product_exp]
  let C := (n:ℝ)*b
  have hi := (total_B hf n).int (law μ n)
  have hg := (total_B hf n).es.int (law μ n)
  have hi' := (hi.add (integrable_const (1-C))).const_mul (Real.exp C)
  have ht := setIntegral_mono_on (f:=fun w => Real.exp C*(total f w + (1-C)))
    hi'.integrableOn hg.integrableOn a.meas (fun w _ => by
      have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (total f w-C)) (Real.exp_pos C).le
      rw [← Real.exp_add,add_sub_cancel] at hh
      linarith)
  refine le_trans ?_ (ht.trans (setIntegral_le_integral hg
    (ae_of_all _ fun _ => (Real.exp_pos _).le)))
  rw [integral_const_mul,integral_add hi.integrableOn (integrable_const _),
    a.identity f hf,setIntegral_const,smul_eq_mul,mul_comm _ (Real.exp (n*b))]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold C
  linarith [mul_le_mul_of_nonneg_left hb (mul_nonneg a.pos.le (Nat.cast_nonneg n))]

theorem Cond.cost (a : Cond μ E h) :
    (law μ n).real E ≤ Real.exp (-(n*entropy μ h)) := by
  have hle (s : ℝ) (hs : 0 < s) : (law μ n).real E * Real.exp (n*entropy μ h) ≤ (1+s)^n := by
    let F := fun x => Real.log (h x+s)
    have hp (x) : 0 < h x+s := add_pos_of_nonneg_of_pos (a.den.nn x) hs
    have hf : B F := by
      obtain ⟨b,_,hb⟩ := a.bounded.bd
      apply B.of_bound (a.den.meas.add_const s).log (c:=max |Real.log s| |Real.log (b+s)|)
      intro x
      apply abs_le.mpr
      constructor
      · have hl := Real.log_le_log hs (le_add_of_nonneg_left (a.den.nn x))
        exact le_trans (neg_le_neg (le_max_left _ _)) ((neg_abs_le _).trans hl)
      exact (Real.log_le_log (hp x) (add_le_add_left ((le_abs_self _).trans (hb x)) s)).trans
        ((le_abs_self _).trans (le_max_right _ _))
    have hi : entropy μ h ≤ ∫ x, h x*F x ∂μ := by
      apply integral_mono a.den.fin ((a.bounded.mul hf).int _)
      intro x
      rcases (a.den.nn x).eq_or_lt with he|he
      · simp [← he]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log he (le_add_of_nonneg_right hs.le)) he.le
    refine (a.exp hf _ hi).trans_eq ?_
    simp only [F,Real.exp_log (hp _),integral_add a.den.int (integrable_const s),
      a.den.mass,integral_const,probReal_univ,one_smul]
  have ht : Tendsto (fun s : ℝ => (1+s)^n) (𝓝[>] 0) (𝓝 1) := by
    have he : Tendsto (fun s : ℝ => (1+s)^n) (𝓝[>] 0) (𝓝 ((1+(0:ℝ))^n)) :=
      (show Continuous (fun s : ℝ => (1+s)^n) by fun_prop).continuousWithinAt
    simpa using he
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hle s hs
end Paper3.Lap
