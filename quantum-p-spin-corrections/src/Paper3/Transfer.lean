module

public import Paper3.Restricted
@[expose] public section

noncomputable section
open MeasureTheory
namespace Paper3
variable {n p : ℕ}

theorem tilted_point {w m F A s : ℝ} (hw : 0 ≤ w) (hm : 0 < m) (hs : 0 < s)
    (hF : w ≤ Real.exp F) :
    2 * Real.exp (s*(Real.log m-A)) * ((1+s)*(w/m)-s) ≤
      w^2/m^2 + Real.exp (2*s*(F-A)) := by
  have h : (1+s)*(w/m)-s ≤ (w/m)*Real.exp (s*(F - Real.log m)) := by
    rcases hw.eq_or_lt with h|h
    · simp [← h,hs.le]
    have hl := Real.log_le_sub_one_of_pos (div_pos hm h)
    rw [Real.log_div hm.ne' h.ne'] at hl
    have hu := Real.log_le_log h hF
    rw [Real.log_exp] at hu
    have hk : 1-m/w ≤ F-Real.log m := by linarith
    have hj := (mul_le_mul_of_nonneg_left hk hs.le)
    have hh : s*(1-m/w)+1 ≤ Real.exp (s*(F-Real.log m)) :=
      (add_le_add_left hj 1).trans (Real.add_one_le_exp _)
    exact le_trans (le_of_eq (by field_simp; ring : (1+s)*(w/m)-s = (w/m)*(s*(1-m/w)+1)))
      (mul_le_mul_of_nonneg_left hh (div_pos h hm).le)
  calc
    _ ≤ 2 * Real.exp (s*(Real.log m-A)) * ((w/m)*Real.exp (s*(F-Real.log m))) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * (w/m) * Real.exp (s*(F-A)) := by
      rw [mul_mul_mul_comm,← Real.exp_add]; ring_nf
    _ ≤ _ := by
      rw [← div_pow,show 2*s*(F-A) = s*(F-A)+s*(F-A) by ring,Real.exp_add]
      nlinarith [sq_nonneg (w/m - Real.exp (s*(F-A)))]

variable (μ : Measure (Paths n)) [IsFiniteMeasure μ]

theorem restricted_upper (hm : 0 < μ.real Set.univ) (p : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    Real.exp (∫ g, logTrace μ L g ∂disorder n p) ≤
    ∫ g, pathTrace μ L g ∂disorder n p := by
  have he (g : Couplings n p) : Real.exp (logTrace μ L g) = pathTrace μ L g :=
    Real.exp_log (trace_positive μ hm g hL)
  have hi : Integrable (fun g => Real.exp (logTrace μ L g)) (disorder n p) := by
    simp only [he]
    exact (annealed_fubini μ p hL).integral_prod_right
  simpa only [he] using Conc.jensen (logTrace_int μ hm p hL) hi

theorem restricted_lower (hm : 0 < μ.real Set.univ) (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {W : Couplings n p → ℝ} (hw : ∀ g, 0 ≤ W g ∧ W g ≤ pathTrace μ L g)
    (hi : Integrable W (disorder n p)) (hi2 : Integrable (fun g => W g ^ 2) (disorder n p))
    {m : ℝ} (hpos : 0 < m) (hmean : (∫ g, W g ∂disorder n p) = m)
    {d s : ℝ} (hd : 0 ≤ d) (hs : 0 < s)
    (h2 : (∫ g, W g ^ 2 ∂disorder n p)/m^2 ≤ Real.exp (n*d)) :
    Real.log m / n - d/s - 2*s*L^2 ≤ (∫ g, logTrace μ L g ∂disorder n p)/n := by
  let A := ∫ g, logTrace μ L g ∂disorder n p
  let C := 2*Real.exp (s*(Real.log m-A))
  obtain ⟨hmgi,hmg⟩ := restricted_mgf μ hm hn p hL (2*s)
  have hh := integral_mono
    ((((hi.div_const m).const_mul (1+s)).sub (integrable_const s)).const_mul C)
    ((hi2.div_const (m^2)).add hmgi)
    (fun g => tilted_point (A:=A) (F:=logTrace μ L g) (hw g).1 hpos hs
      (by rw [logTrace,Real.exp_log (trace_positive μ hm g hL)]; exact (hw g).2))
  simp only [Pi.add_apply,Pi.sub_apply] at hh
  rw [integral_const_mul, integral_sub ((hi.div_const m).const_mul _) (integrable_const _),
      integral_const_mul,integral_div,hmean,div_self hpos.ne',mul_one,integral_const,probReal_univ,one_smul,add_sub_cancel_right,
      integral_add (hi2.div_const _) hmgi,integral_div] at hh
  have h := hh.trans (add_le_add h2 hmg)
  let D := n*d + (n:ℝ)*(2*s)^2*L^2/2
  have h₁ : Real.exp (n*d) ≤ Real.exp D := Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (by positivity))
  have h₂ : Real.exp ((n:ℝ)*(2*s)^2*L^2/2) ≤ Real.exp D := Real.exp_le_exp.mpr
    (le_add_of_nonneg_left (by positivity))
  have he : s*(Real.log m-A) ≤ D := by
    apply Real.exp_le_exp.mp
    simp only [mul_one,C] at h
    linarith
  change _ ≤ A / (n:ℝ)
  unfold D at he
  field_simp
  linarith
end Paper3
