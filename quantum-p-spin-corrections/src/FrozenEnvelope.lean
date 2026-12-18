module

public import FrozenTrial
public import Paper3.StaticEnvelopes
@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology ProbabilityTheory
namespace Paper3.FrozenTrial
variable {n p : ℕ} {β Γ m : ℝ}
theorem static_log_le_peak (q : Couplings n p) {s : ℝ} (hs : 0 ≤ s) :
    Real.log (Z s 0 q) ≤ s * High.peak q := by
  apply (Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le (Z_bounds s 0 q).1)).mpr
  rw [Z_static,div_le_iff₀ (by positivity)]
  calc
    ∑ x, Real.exp (s*U q x) ≤ ∑ _x : Spin n, Real.exp (s*High.peak q) :=
      sum_le_sum fun x _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (High.below q x) hs)
    _ = _ := by simp [card_spin]; ring

theorem log_compare {s : ℝ} (hs : 0 < s) (hb : 0 ≤ β*(1-2*m)^p)
    (hm : m ∈ Set.Icc (0:ℝ) 1) (g : Distinct.Groups n p → ℝ) :
    (β*(1-2*m)^p/s)*Real.log (Z s 0 (Distinct.liftSet g)) +
       (n:ℝ)*(β*Γ*(2*Real.sqrt (m*(1-m))) - Real.log 2) ≤
       Real.log (Z β Γ (Distinct.liftSet g)) := by
  let q := Distinct.liftSet g
  obtain ⟨y,hy⟩ := High.peak_point q
  have hz := physical_trace hm y g β Γ
  have hpos : 0 < Real.exp (β*((1-2*m)^p*U q y+Γ*(n*(2*Real.sqrt (m*(1-m)))))) / 2^n := by positivity
  have ht := Real.log_le_log hpos hz
  rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at ht
  have he := mul_le_mul_of_nonneg_left (static_log_le_peak q hs.le) (div_nonneg hb hs.le)
  rw [hy] at he
  have hs' : β*(1-2*m)^p/s*(s*U q y) = β*(1-2*m)^p * U q y := by field_simp
  rw [hs'] at he
  change _ ≤ Real.log (Z β Γ q)
  change _ ≤ Real.log (Z β Γ q) at ht
  linarith

theorem finite_compare (hn : 0 < n) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) {s : ℝ} (hs : 0 < s)
    (hb : 0 ≤ β*(1-2*m)^p) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    β*(1-2*m)^p/s*Distinct.pressure n p s 0 +
      (β*Γ*(2*Real.sqrt (m*(1-m))) - Real.log 2) ≤ Paper3.pressure n p β Γ := by
  let μ := Conc.product (Distinct.Groups n p)
  let b := β*(1-2*m)^p/s
  let c := β*Γ*(2*Real.sqrt (m*(1-m))) - Real.log 2
  let F (g : Distinct.Groups n p → ℝ) := Real.log (Z s 0 (Distinct.liftSet g))
  let G (g : Distinct.Groups n p → ℝ) := Real.log (Z β Γ (Distinct.liftSet g))
  have hi : Integrable F μ := Distinct.set_integrable n p hs.le le_rfl
  have hj : Integrable G μ := Distinct.set_integrable n p hβ hΓ
  have hx : (∫ g, b*F g+n*c ∂μ) ≤ ∫ g, G g ∂μ :=
    integral_mono ((hi.const_mul b).add (integrable_const _)) hj (fun g => log_compare hs hb hm g)
  rw [integral_add (hi.const_mul b) (integrable_const _),integral_const_mul,integral_const,
     probReal_univ,one_smul] at hx
  apply le_trans _ (sub_nonneg.mp (Distinct.finite_difference hn p hβ hΓ).1)
  change b*((∫ g, F g ∂μ)/n)+c ≤ (∫ g, G g ∂μ)/n
  rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
  refine le_trans (le_of_eq ?_) hx
  field_simp

theorem original_lower_guard {t : ℝ} (hg : High.Guard p t 0) (ht : 0 ≤ t)
    (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (hm : m ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ β*(1-2*m)^p) :
    β*(1-2*m)^p*t + β*Γ*(2*Real.sqrt (m*(1-m))) - Real.log 2 ≤ lower β Γ p := by
  let b := β*(1-2*m)^p
  let c := β*Γ*(2*Real.sqrt (m*(1-m))) - Real.log 2
  have hall (s : ℝ) (hs : 0 < s) : b/s*(s*t-t^2-2)+c ≤ lower β Γ p := by
    have hS := hg.static ht hs.le
    have hlow := eventually_lt_of_lt_liminf (show s*t-t^2-1 < lower s 0 p by linarith) (Thermo.pressure_bounds p hs.le (le_refl 0)).2
    have hdiff := (Distinct.difference_zero p hs.le (le_refl 0)).eventually_lt_const zero_lt_one
    apply le_liminf_of_le (Thermo.pressure_bounds p hβ hΓ).1.isCoboundedUnder_ge
    filter_upwards [hlow,hdiff,eventually_gt_atTop 0] with n hn hd hn0
    change _ < Paper3.pressure n p s 0 at hn
    change Paper3.pressure n p s 0 - Distinct.pressure n p s 0 < 1 at hd
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith : s*t-t^2-2 ≤ Distinct.pressure n p s 0) (div_nonneg hb hs.le)) (le_refl c))
      (finite_compare hn0 hβ hΓ hs hb hm)
  have hb0 : 0 ≤ b := hb
  let d := b*(t^2+2)+1
  have hd : 0 < d := by dsimp [d]; positivity
  apply le_of_forall_pos_le_add
  intro ε he
  have h := hall (d/ε) (div_pos hd he)
  have hx : b/(d/ε)*((d/ε)*t-t^2-2) = b*t - ε*(d-1)/d := by
    field_simp [hd.ne',he.ne']; dsimp [d]; ring
  rw [hx] at h
  have hcut : ε*(d-1)/d ≤ ε := (div_le_iff₀ hd).mpr (by nlinarith)
  change b*t + β*Γ*(2*Real.sqrt (m*(1-m))) - Real.log 2 ≤ _
  dsimp [c] at h
  linarith
#print axioms original_lower_guard
end Paper3.FrozenTrial
