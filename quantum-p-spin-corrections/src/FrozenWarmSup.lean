module

public import FrozenWarmSequence
public import UnfrozenSup

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical Topology

namespace Paper3.FrozenShort
open Paper3.UnfrozenUpper

theorem warmDefect_physical {L : ℝ} (hL : 0<L) (p : ℕ)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] (hα : actProb ν≤1/2) :
    warmDefect L p ν =
       L^2-(∫ z, (∫ w, Paper3.Thermo.pair w z ∂ν)^p ∂Paper3.Thermo.area L) := by
  let V := clockMeasure L
  have hm : Measurable (fun z : ℝ×ℝ => powerLoss p (dprob ν z.1 z.2)) :=
    measurable_const.sub ((measurable_const.sub (measurable_const.mul (dprob_meas ν))).pow_const _)
  have hi : Integrable (fun z : ℝ×ℝ => powerLoss p (dprob ν z.1 z.2)) (V.prod V) :=
    integrable_bit_general hm (fun z =>
      ⟨powerLoss_nonneg (prob_bounds hL ν z.1 z.2).2.1.1
        ((prob_bounds hL ν z.1 z.2).2.1.2.trans hα),
       powerLoss_le_one ((prob_bounds hL ν z.1 z.2).2.1.2.trans hα)⟩)
  have he (z : ℝ×ℝ) : (∫ w,Paper3.Thermo.pair w z ∂ν)^p = 1-powerLoss p (dprob ν z.1 z.2) := by
    have hh (w : Paper3.Loop) :
        Paper3.Thermo.pair w z = 1-2*disbit w z.1 z.2 := by
      unfold Paper3.Thermo.pair Paper3.Thermo.pm disbit
      cases Paper3.value w z.1 <;> cases Paper3.value w z.2 <;> norm_num
    simp_rw [hh]
    rw [integral_sub (integrable_const _) ((disbit_integrable (s:=z.1) (t:=z.2) ν).const_mul _),
      integral_const_mul]
    simp [dprob,powerLoss]
  have hM : (V.prod V).real univ=L^2 := by
    rw [Measure.real,← Set.univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul]
    change V.real univ * V.real univ = L^2
    rw [clock_length hL.le,pow_two]
  simp_rw [he]
  change (∫ z, powerLoss p (dprob ν z.1 z.2) ∂V.prod V)=
    L^2-(∫ z, (1-powerLoss p (dprob ν z.1 z.2)) ∂V.prod V)
  rw [integral_sub (integrable_const _) hi,integral_const,smul_eq_mul,mul_one,hM]
  ring

theorem static_defect {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) (p : ℕ) :
    warmDefect L p (staticDensity hL hΓ).law=0 := by
  have hd (s t : ℝ) : dprob (staticDensity hL hΓ).law s t=0 := by
    unfold dprob
    rw [(staticDensity hL hΓ).expect]
    have hz (ω : Paper3.Loop) : (staticDensity hL hΓ).val ω*disbit ω s t=0 := by
      change staticLoops.indicator (fun _=>1) ω*disbit ω s t=0
      by_cases h : ω.2.1=0 <;> simp [Set.indicator,staticLoops,disbit,Paper3.value,h]
    simp_rw [hz]
    exact integral_zero _ _
  simp [warmDefect,hd,powerLoss]

def frozenValues (L Γ : ℝ) (p : ℕ) (θ d e : ℝ) : Set ℝ :=
  {v | ∃ f : LoopDensity L Γ, actProb f.law≤d ∧ warmDefect L p f.law≤L^2*e ∧
    v=frozenScore L Γ p θ f.law f.val}

theorem frozenValues_nonempty {L Γ θ d e : ℝ} (hL : 0≤L) (hΓ : 0≤Γ)
    (hd : 0≤d) (he : 0≤e) (p : ℕ) : (frozenValues L Γ p θ d e).Nonempty := by
  refine ⟨_,staticDensity hL hΓ,?_,?_,rfl⟩
  · simpa [static_activity hL hΓ] using hd
  · simpa [static_defect hL hΓ] using mul_nonneg (sq_nonneg L) he

/-- The source's closed cuts may reach zero. No existence of actual optimizers,
    positivity of radii, or auxiliary selection hypothesis is needed. -/
theorem shorter_circle_pressure_from_closed_sup {L Γ : ℝ} (hL : 2*a<L) (hL' : L<4*a)
    (hΓ : 0≤Γ) (W d e : ℕ → ℝ) (hd : ∀ p, 0≤d p) (he : ∀ p, 0≤e p)
    (hd0 : Tendsto d atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (hfrac : ∀ᶠ p in atTop, W p ≤ L*a-Real.log 2 + sSup (frozenValues L Γ p (2*a/L) (d p) (e p))) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ p : ℕ in atTop, (p:ℝ)*(W p-(L*a-Real.log 2))≤frozen1 L Γ+eps := by
  have hL0 : 0<L := by linarith [a_pos]
  let θ := 2*a/L
  have hθ : 1/2<θ := (lt_div_iff₀ hL0).mpr (by linarith)
  have hθ' : θ≤1 := (div_le_one hL0).mpr hL.le
  have hc : Γ^2/θ=frozen1 L Γ := by unfold θ frozen1; field_simp [a_pos.ne',hL0.ne']
  intro eps heps
  let err (p : ℕ) := eps/(2*((p:ℝ)+1))
  have herr (p : ℕ) : 0<err p := by dsimp [err]; positivity
  have hn (p : ℕ) : ∃ f : LoopDensity L Γ, actProb f.law≤d p ∧
      warmDefect L p f.law≤L^2*e p ∧
      sSup (frozenValues L Γ p θ (d p) (e p))-err p<frozenScore L Γ p θ f.law f.val := by
    have hV := frozenValues_nonempty (θ:=θ) hL0.le hΓ (hd p) (he p) p
    obtain ⟨v,⟨f,hf,hF,rfl⟩,hv⟩ := exists_lt_of_lt_csSup hV
      (sub_lt_self (sSup (frozenValues L Γ p θ (d p) (e p))) (herr p))
    exact ⟨f,hf,hF,hv⟩
  choose f h using hn
  have hα : ∀ᶠ p in atTop, actProb (f p).law≤1/2 :=
    (hd0.eventually_le_const (show 0<(1:ℝ)/2 by norm_num)).mono (fun p hp => (h p).1.trans hp)
  have hS : Tendsto (fun p=>warmDefect L p (f p).law) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using he0.const_mul (L^2))
      (hα.mono (fun p hp=>warmDefect_nonneg hL0 p (f p).law hp))
      (Eventually.of_forall (fun p=>(h p).2.1))
  have hv := strict_frozen_variational hL0 hΓ hθ hθ' (fun p=>(f p).law) (fun p=>(f p).val)
    (fun p=>(f p).nonneg) (fun p=>(f p).int) (fun p=>(f p).norm) (fun p=>(f p).ent_int)
    (fun p=>(f p).expect) hα hS (eps/2) (half_pos heps)
  filter_upwards [hfrac,hv] with p hp hV
  have hErr : (p:ℝ)*err p≤eps/2 := by
    unfold err
    have hh : 0<2*((p:ℝ)+1) := by positivity
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hh).2 (by nlinarith)
  change W p≤L*a-Real.log 2+sSup (frozenValues L Γ p θ (d p) (e p)) at hp
  have hscore : W p-(L*a-Real.log 2)≤frozenScore L Γ p θ (f p).law (f p).val+err p :=
    by linarith [hp,(h p).2.2]
  have hMul := mul_le_mul_of_nonneg_left hscore (Nat.cast_nonneg p)
  rw [mul_add] at hMul
  linarith

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.warmDefect_physical
#print axioms Paper3.FrozenShort.shorter_circle_pressure_from_closed_sup
