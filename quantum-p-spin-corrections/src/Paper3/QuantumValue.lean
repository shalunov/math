module

public import Paper3.SecondRatio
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
def Qvalue (β Γ : ℝ) (p : ℕ) (r : ℝ) := free β Γ + sSup (values (bare β Γ) p β r)

theorem Qlimit (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (hp : 2 ≤ p) (hr : 0 < r)
    (hc : ∀ n : ℕ, 0 < n → Small p β (Qset β Γ r n)) :
    Tendsto (fun n => restricted n p β Γ (Qset β Γ r n)) atTop (𝓝 (Qvalue β Γ p r)) := by
  have := bare_fin hβ hΓ
  have ht : Tendsto (fun n => Real.log (Qmean β Γ r p n)/n) atTop (𝓝 (Qvalue β Γ p r)) :=
    restricted_laplace hβ hΓ p hr
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let u := (Qvalue β Γ p r-b)/3
    have hu : 0 < u := by unfold u;linarith
    let s := u/(1+2*β^2)
    have hs : 0 < s := by unfold s; positivity
    have hsu : 2*s*β^2 < u := by
      have he : s*(1+2*β^2)=u := div_mul_cancel₀ _ (by positivity)
      linarith
    filter_upwards [eventually_gt_atTop 0,Qpos hβ hΓ p hr,
      Qsecond hβ hΓ hp hr hc (mul_pos hu hs),
      ht.eventually_const_lt (sub_lt_self _ hu)] with n hn hpos h₂ h₁
    let E := Qset β Γ r n
    let m := (law (bare β Γ) n).restrict E
    have hm : 0 < m.real Set.univ := by
      apply ENNReal.toReal_pos _ (measure_ne_top _ _)
      intro hz
      have he := Measure.measure_univ_eq_zero.mp hz
      change 0 < ∫ g, pathTrace m β g ∂disorder n p at hpos
      simp [he,pathTrace] at hpos
    have hh := restricted_lower m hm hn hβ (W:=pathTrace m β)
      (fun g => ⟨(trace_positive _ hm g hβ).le,le_rfl⟩)
      (annealed_fubini m p hβ).integral_prod_right (pair_second m p hβ).1
      hpos rfl (mul_pos hu hs).le hs h₂
    rw [mul_div_cancel_right₀ _ hs.ne'] at hh
    refine lt_of_lt_of_le ?_ hh
    linarith [show 3*u=Qvalue β Γ p r-b by unfold u;ring]
  intro b hb
  exact (ht.eventually_lt_const hb).mono fun _ h =>
    lt_of_le_of_lt (piece_jensen hβ hΓ p _) h

theorem quantum_value (hβ : 0 < β) (hΓ : 0 < Γ) (hq : rem β < free β Γ) :
    ∃ b, Shrinks b ∧ ∀ᶠ p in atTop,
      Tendsto (fun n => pressure n p β Γ) atTop (𝓝 (Qvalue β Γ p (b p))) ∧
      Tendsto (fun n => Distinct.pressure n p β Γ) atTop (𝓝 (Qvalue β Γ p (b p))) := by
  obtain ⟨b,hb,hl⟩ := quantum_pressure hβ hΓ.le hq
  refine ⟨b,hb,?_⟩
  filter_upwards [hl,small_eventual hβ hΓ hb,eventually_ge_atTop 2] with p h ht hp
  have ha := Qlimit hβ.le hΓ.le hp (hb.2.2 p).1 ht
  have hu : Tendsto (fun n => pressure n p β Γ) atTop (𝓝 (Qvalue β Γ p (b p))) := by
    have hx := ha.sub h.1
    rw [sub_zero] at hx
    exact hx.congr fun _ => sub_sub_cancel _ _
  exact ⟨hu,by simpa using hu.sub (Distinct.difference_zero p hβ.le hΓ.le)⟩

theorem quantum_exists (hβ : 0 < β) (hΓ : 0 < Γ) (hq : rem β < free β Γ) :
    ∀ᶠ p in atTop, volumeLimit β Γ p := by
  obtain ⟨_,_,h⟩ := quantum_value hβ hΓ hq
  exact h.mono fun _ hp => ⟨_,hp.1⟩

theorem quantum_envelopes (hβ : 0 < β) (hΓ : 0 < Γ) (hq : rem β < free β Γ) :
    ∃ b, Shrinks b ∧ ∀ᶠ p in atTop,
      Paper3.lower β Γ p = Qvalue β Γ p (b p) ∧ Paper3.upper β Γ p = Qvalue β Γ p (b p) := by
  obtain ⟨b,hb,h⟩ := quantum_value hβ hΓ hq
  exact ⟨b,hb,h.mono fun _ hp => ⟨hp.1.liminf_eq,hp.1.limsup_eq⟩⟩
end Paper3.Lap
