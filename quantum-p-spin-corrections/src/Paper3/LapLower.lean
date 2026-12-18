module

public import Paper3.TensorCost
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

theorem Density.cost_event (a : Density μ h) {E : Set (Paths n)} (he : MeasurableSet E)
    (b : ℝ) : (law (changeLaw μ h) n).real E * b - n*entropy μ h ≤
      (law μ n).real E * Real.exp b := by
  have := a.prob
  let F := E.indicator (fun _ => b)
  have hf : B F := by
    apply B.of_bound (measurable_const.indicator he) (c:=|b|)
    intro w
    by_cases hw : w ∈ E <;> simp [hw]
  let H := E.indicator (fun _ => Real.exp b)
  have hi : Integrable H (law μ n) := (integrable_const _).indicator he
  have ht := (a.cost_test hf).trans (integral_mono (hf.es.int _) (hi.add (integrable_const 1))
    (fun w => by
      change Real.exp (F w) ≤ H w + 1
      by_cases hw : w ∈ E <;> simp [H,F,hw]))
  simp only [Pi.add_apply] at ht
  rw [integral_add hi (integrable_const _)] at ht
  simp only [F,H,integral_indicator he,setIntegral_const,smul_eq_mul] at ht
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at ht
  linarith

theorem lower_sets (a : Density μ h) {S : (n : ℕ) → Set (Paths n)}
    (hmS : ∀ n, MeasurableSet (S n))
    (htyp : ∀ t : ℝ, t < 1 → ∀ᶠ n in atTop, t < (law (changeLaw μ h) n).real (S n))
    (p : ℕ) (hβ : 0 ≤ β) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    Real.exp (n*(energyP p β (changeLaw μ h)-entropy μ h-2*ε)) ≤ integralZ μ p β (S n) := by
  let ν := changeLaw μ h
  have : IsProbabilityMeasure ν := a.prob
  let D := entropy μ h
  have hd : 0 < D+ε := add_pos_of_nonneg_of_pos a.nonneg hε
  let s := (D/(D+ε)+1)/2
  have hs : s < 1 := by
    have hh : D/(D+ε) < 1 := (div_lt_one hd).2 (lt_add_of_pos_right _ hε)
    unfold s; linarith
  let t := (s+1)/2
  have ht : t < 1 := by unfold t;linarith
  have hlim : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hp : 0 < s*(D+ε)-D := by
    unfold s
    rw [div_mul_eq_mul_div,mul_comm ((D / (D + ε)) + 1),mul_add,mul_div_cancel₀ _ hd.ne']
    linarith
  filter_upwards [htyp t ht,grid_typical ν p β hε ht,
    hlim.eventually_le_const hp,eventually_gt_atTop 0] with n hb hg hl hn
  obtain ⟨E,he,hm,hg⟩ := hg
  let A := S n
  have hmA := hmS n
  have hq : s < (law ν n).real (E ∩ A) := by
    have hu := measureReal_union_le (μ:=law ν n) Eᶜ Aᶜ
    rw [← Set.compl_inter,measureReal_compl (he.inter hmA),measureReal_compl he,
      measureReal_compl hmA,probReal_univ] at hu
    change t < (law ν n).real A at hb
    unfold t at hb hm
    linarith
  have hn' : (0:ℝ) < n := by positivity
  have hc : 1 ≤ (law μ n).real (E ∩ A) * Real.exp (n*(D+ε)) := by
    refine le_trans ?_ (a.cost_event (he.inter hmA) (n*(D+ε)))
    change 1 ≤ (law ν n).real (E ∩ A) * (n*(D+ε))-n*D
    linarith [(div_le_iff₀ hn').mp hl,mul_le_mul_of_nonneg_right hq.le
      (mul_pos hn' hd).le]
  let B₀ := energyP p β ν
  have hi := (weight_B n p hβ).int (law μ n)
  have hv := setIntegral_mono_on (f:=fun _ => Real.exp (n*(B₀-ε)))
    (integrable_const _).integrableOn hi.integrableOn (he.inter hmA)
    (fun w hw => Real.exp_le_exp.mpr (by
      change n*(B₀-ε) ≤ actionCov p β w w/2
      unfold B₀; linarith [(abs_le.mp (hg w hw.1)).1]))
  rw [setIntegral_const,smul_eq_mul] at hv
  refine le_trans ?_ (hv.trans (setIntegral_mono_set hi.integrableOn
    (ae_of_all _ fun _ => (Real.exp_pos _).le) (Set.inter_subset_right.eventuallyLE)))
  have hx := mul_le_mul_of_nonneg_right hc (Real.exp_pos (n*(B₀-D-2*ε))).le
  rw [one_mul,mul_assoc,← Real.exp_add,show n*(D+ε)+n*(B₀-D-2*ε)=n*(B₀-ε) by ring] at hx
  exact hx

theorem lower (a : Density μ h) (ha : Fits μ (changeLaw μ h) r)
    (p : ℕ) (hβ : 0 ≤ β) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    Real.exp (n*(energyP p β (changeLaw μ h)-entropy μ h-2*ε)) ≤ region μ p β r n := by
  have := a.prob
  exact lower_sets a (bl_meas μ code_meas r) (fun _ ht => near_ball ha ht) p hβ hε
end Paper3.Lap
