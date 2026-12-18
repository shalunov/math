module

public import Paper3.Retained
public import Paper3.AuxGuard
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {g : (n : ℕ) → Ω → Couplings n p}
def window (p : ℕ) (f : ℕ → ℝ) :=
  edge p ≤ liminf f atTop ∧ limsup f atTop ≤ a ∧
    ∀ u : ℝ, 0 < u → ∀ᶠ n in atTop, edge p-u ≤ f n ∧ f n ≤ a+u

theorem Ready.stable (hp : Ready p) (f : ℕ → ℝ)
    (hf : Tendsto (fun n => f n-maximum n p) atTop (𝓝 0)) : window p f := by
  have ht := (hp.exact hp.close.1.le le_rfl).maximum hp.close.1.le
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun n => maximum n p) := by
    refine ⟨-1,?_⟩
    change ∀ᶠ n : ℕ in atTop, -1 ≤ maximum n p
    exact (eventually_gt_atTop 0).mono fun _ hn => peak_floor hn p
  have he (u : ℝ) (hu : 0 < u) : ∀ᶠ n in atTop, edge p-u ≤ f n ∧ f n ≤ a+u := by
    filter_upwards [eventually_gt_atTop 0, hf.eventually_lt_const hu,
      hf.eventually_const_lt (show -(u/2)<0 by linarith),
      eventually_lt_of_lt_liminf (show edge p-u/2 < liminf (fun n => maximum n p) atTop
        from lt_of_lt_of_le (by linarith) ht) hb] with n hn h₁ h₂ h₃
    constructor <;> linarith [peak_upper hn p]
  have hl : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨edge p-1,(he 1 zero_lt_one).mono fun _ h => h.1⟩
  have hu : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨a+1,(he 1 zero_lt_one).mono fun _ h => h.2⟩
  refine ⟨?_,?_,he⟩
  · apply le_of_forall_pos_le_add
    intro u h
    rw [← sub_le_iff_le_add]
    exact le_liminf_of_le hu.isCoboundedUnder_ge ((he u h).mono fun _ hx => hx.1)
  apply le_of_forall_pos_le_add
  intro u h
  exact limsup_le_of_le hl.isCoboundedUnder_le ((he u h).mono fun _ hx => hx.2)

theorem Ready.expectations (hp : Ready p) :
    window p (fun n => maximum n p) ∧ window p (fun n => retainedMean n p) := by
  have hh := hp.order
  exact ⟨hp.stable _ (by simp),hp.stable _ (retained_gap_zero (by omega))⟩

theorem self_averaging (hg : ∀ n, MeasurePreserving (g n) μ (disorder n p))
    (F : ∀ n, Couplings n p → ℝ) (hm : ∀ n, Measurable (F n))
    (hc : ∀ n, 0 < n → centered (F n) 1) :
    ∀ᵐ x ∂μ, Tendsto (fun n => F n (g n x)/n - (∫ y, F n y ∂disorder n p)/n) atTop (𝓝 0) := by
  let X (n : ℕ) (x : Ω) := F n (g n x) - ∫ y, F n y ∂disorder n p
  have hb : Thermo.Bound μ 1 X := by
    intro n hn s
    let G (y : Couplings n p) := Real.exp (s*(F n y - ∫ z, F n z ∂disorder n p))
    obtain ⟨hi,hu⟩ := hc n hn s
    have hG : Measurable G := (measurable_const.mul ((hm n).sub measurable_const)).exp
    refine ⟨(hg n).integrable_comp_of_integrable (g:=G) hi,?_⟩
    have he := integral_map (μ:=μ) (hg n).measurable.aemeasurable hG.aestronglyMeasurable
    rw [(hg n).map_eq] at he
    exact he.symm.trans_le hu
  simpa only [X,sub_div] using Thermo.self_average zero_lt_one hb

theorem Ready.almost_sure (hp : Ready p)
    (hg : ∀ n, MeasurePreserving (g n) μ (disorder n p)) :
    ∀ᵐ x ∂μ, window p (fun n => peak (g n x)/n) ∧ window p (fun n => retained (g n x)/n) := by
  have hh := hp.order
  filter_upwards [self_averaging hg (fun _ => peak) (fun n => peak_meas n p)
    (fun _ hn => peak_centered hn p), self_averaging hg (fun _ => retained)
    (fun n => retained_meas n p) (fun _ hn => retained_centered hn p)] with x hx hy
  refine ⟨hp.stable _ hx,hp.stable _ ?_⟩
  have h : Tendsto (fun n => retained (g n x)/n - retainedMean n p) atTop (𝓝 0) := hy
  simpa only [sub_add_sub_cancel,add_zero] using h.add (retained_gap_zero (p:=p) (by omega))
end Paper3.High
