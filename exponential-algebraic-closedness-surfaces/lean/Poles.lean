module
public import Surplus
public import Mathlib.Analysis.Meromorphic.Order
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

/-- Nonzero meromorphic germ at the missing point of a punctured chart. -/
def UnitGerm (b : ℂ → ℂ) := MeromorphicAt b 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), b z ≠ 0

def polar (p : ℂ → ℂ) := meromorphicOrderAt p 0 < 0

theorem UnitGerm.div {b c : ℂ → ℂ} (hb : UnitGerm b) (hc : UnitGerm c) :
    UnitGerm (b / c) := by
  refine ⟨hb.1.div hc.1,?_⟩
  filter_upwards [hb.2,hc.2] with z hz hz'
  exact div_ne_zero hz hz'

/-- Differentiation of a term after division by one pivot.
The logarithmic derivative has at most a simple pole, while the
derivative of a polar phase has a pole of order at least two. -/
theorem pivot_derivative {b p : ℂ → ℂ} (hb : UnitGerm b)
    (hp : MeromorphicAt p 0) (h : polar p) :
    UnitGerm (deriv b + b * deriv p) := by
  have hl : MeromorphicAt (logDeriv b) 0 := hb.1.deriv.div hb.1
  have hl' : -1 ≤ meromorphicOrderAt (logDeriv b) 0 := by
    by_cases hz : meromorphicOrderAt b 0 = 0
    · exact le_trans (WithTop.coe_le_coe.mpr (show (-1 : ℤ) ≤ 0 by decide) : (-1 : WithTop ℤ) ≤ 0) (meromorphicOrderAt_logDeriv_nonneg hb.1 hz)
    · exact (meromorphicOrderAt_logDeriv_eq_neg_one hb.1 hz
        ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hb.1).mpr hb.2)).ge
  have hd : meromorphicOrderAt (deriv p) 0 < -1 := by
    unfold polar at h
    obtain ⟨m,hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
    have hn : m < 0 := by rw [← hm] at h; exact_mod_cast h
    rw [meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hn.ne) hm.symm]
    exact WithTop.coe_lt_coe.mpr (show m-1 < -1 by omega)
  have hn : meromorphicOrderAt (logDeriv b + deriv p) 0 ≠ ⊤ := by
    rw [meromorphicOrderAt_add_eq_right_of_lt hl (hd.trans_le hl')]
    exact ne_top_of_lt hd
  have hg := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hl.add hp.deriv)).mp hn
  refine ⟨hb.1.deriv.add (hb.1.mul hp.deriv),?_⟩
  filter_upwards [hb.2,hg] with z hz he
  have hh := mul_ne_zero hz he
  simp only [logDeriv,Pi.add_apply,Pi.div_apply,mul_add,mul_div_cancel₀ _ hz] at hh
  simpa only [Pi.add_apply,Pi.mul_apply] using hh

def term (b p : ℂ → ℂ) : ℂ → ℂ := fun z => b z * Complex.exp (p z)

theorem term_deriv {b p : ℂ → ℂ} {z : ℂ} (hb : AnalyticAt ℂ b z) (hp : AnalyticAt ℂ p z) :
    HasDerivAt (term b p) (term (deriv b + b * deriv p) p z) z := by
  convert hb.differentiableAt.hasDerivAt.mul hp.differentiableAt.hasDerivAt.cexp using 1
  · rfl
  · simp only [term,Pi.add_apply,Pi.mul_apply]
    ring

theorem remove_pivot {F g B : ℂ → ℂ} {z : ℂ} (hb : AnalyticAt ℂ B z) (hn : B z ≠ 0)
    (hg : AnalyticAt ℂ g z) (he : F =ᶠ[𝓝 z] B * (1 + g)) :
    analyticOrderAt F z ≤ analyticOrderAt (deriv g) z + 1 := by
  have h1 : AnalyticAt ℂ (1 + g) z := analyticAt_const.add hg
  rw [analyticOrderAt_congr he,analyticOrderAt_mul hb h1,
    hb.analyticOrderAt_eq_zero.mpr hn,zero_add]
  by_cases h : (1 + g) z = 0
  · change 1 + g z = 0 at h
    have hh : (1 + g) = (fun w => g w - g z) := by
      funext w
      change 1 + g w = g w - g z
      linear_combination h
    rw [hh,← hg.analyticOrderAt_deriv_add_one]
  · rw [h1.analyticOrderAt_eq_zero.mpr h]
    exact bot_le

variable {ι : Type}
def exponentialSum (s : Finset ι) (b p : ι → ℂ → ℂ) := ∑ i ∈ s, term (b i) (p i)

theorem sum_regular (s : Finset ι) {b p : ι → ℂ → ℂ}
    (hb : ∀ i ∈ s, MeromorphicAt (b i) 0) (hp : ∀ i ∈ s, MeromorphicAt (p i) 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ (exponentialSum s b p) z := by
  have h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i ∈ s, AnalyticAt ℂ (term (b i) (p i)) z := by
    rw [s.eventually_all]
    intro i hi
    filter_upwards [(hb i hi).eventually_analyticAt,(hp i hi).eventually_analyticAt] with z hz hz'
    exact hz.mul hz'.cexp
  exact h.mono (fun _ hz => s.analyticAt_sum hz)
end EAC.ResultI
end
