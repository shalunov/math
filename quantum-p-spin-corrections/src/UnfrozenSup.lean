module

public import VariationalUpper

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Paper3.UnfrozenUpper

def staticDensity {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) : LoopDensity L Γ := by
  let g : Paper3.Loop → ℝ := staticLoops.indicator (fun _=>1)
  let μ := Paper3.bare L Γ
  haveI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [Paper3.bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hg (ω : Paper3.Loop) : g ω=0 ∨ g ω=1 := by
    dsimp [g]; by_cases h : ω∈staticLoops <;> simp [Set.indicator,h]
  refine { val := g
           meas := measurable_const.indicator staticLoops_meas
           nonneg := ?_
           int := (integrable_const (1:ℝ)).indicator staticLoops_meas
           norm := ?_
           ent_int := ?_ }
  · intro ω; rcases hg ω with h|h <;> simp [h]
  · rw [integral_indicator_const (1:ℝ) staticLoops_meas,smul_eq_mul,mul_one]
    simp [Measure.real,staticLoops_mass hL]
  · have hEq : (fun ω=>g ω*Real.log (g ω))=0 := by
      funext ω; rcases hg ω with h|h <;> simp [h]
    rw [hEq]
    exact integrable_zero _ _ μ

theorem static_activity {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) :
    actProb (staticDensity hL hΓ).law=0 := by
  rw [actProb,(staticDensity hL hΓ).expect]
  have hz (ω : Paper3.Loop) : (staticDensity hL hΓ).val ω*activeLoop ω=0 := by
    change staticLoops.indicator (fun _=>1) ω*activeLoop ω=0
    by_cases h : ω.2.1=0 <;> simp [Set.indicator,staticLoops,activeLoop,h]
  simp_rw [hz]
  exact integral_zero _ _

theorem static_entropy {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) :
    logEntropy (Paper3.bare L Γ) (staticDensity hL hΓ).val=0 := by
  unfold logEntropy
  have hz (ω : Paper3.Loop) : (staticDensity hL hΓ).val ω*Real.log ((staticDensity hL hΓ).val ω)=0 := by
    change staticLoops.indicator (fun _=>1) ω*Real.log (staticLoops.indicator (fun _=>1) ω)=0
    by_cases h : ω.2.1=0 <;> simp [Set.indicator,staticLoops,h]
  simp_rw [hz]
  exact integral_zero _ _

theorem static_score {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) (p : ℕ) :
    (staticDensity hL hΓ).score p=0 := by
  have hd (s t : ℝ) : dprob (staticDensity hL hΓ).law s t=0 := by
    unfold dprob
    rw [(staticDensity hL hΓ).expect]
    have hz (ω : Paper3.Loop) : (staticDensity hL hΓ).val ω*disbit ω s t=0 := by
      change staticLoops.indicator (fun _=>1) ω*disbit ω s t=0
      by_cases h : ω.2.1=0 <;> simp [Set.indicator,staticLoops,disbit,Paper3.value,h]
    simp_rw [hz]
    exact integral_zero _ _
  unfold LoopDensity.score fullLoss lossRow
  simp_rw [hd,powerLoss]
  simp [static_entropy hL hΓ]

def scoreValues (L Γ : ℝ) (p : ℕ) (d : ℝ) : Set ℝ :=
    {v | ∃ f : LoopDensity L Γ, actProb f.law<d ∧ v=f.score p}

theorem scoreValues_nonempty {L Γ d : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) (hd : 0<d) (p : ℕ) :
    (scoreValues L Γ p d).Nonempty :=
  ⟨0,staticDensity hL hΓ,by rwa [static_activity hL hΓ],(static_score hL hΓ p).symm⟩

theorem scoreValues_bddAbove {L Γ d : ℝ} (hL : 0<L) (hΓ : 0≤Γ) (hd : d≤1/2) (p : ℕ) :
    BddAbove (scoreValues L Γ p d) := by
  refine ⟨Real.log (Real.cosh (L*Γ)),?_⟩
  rintro v ⟨f,hact,rfl⟩
  have h := active_entropy_bound hL.le hΓ (T:=0) le_rfl (Eventually.of_forall f.nonneg)
    f.int f.norm f.ent_int
  have hl := fullLoss_nonneg hL p f.law (hact.le.trans hd)
  unfold LoopDensity.score
  simp only [neg_zero,Real.exp_zero,mul_one,zero_mul,add_zero] at h
  have h' : 1+(Real.cosh (L*Γ)-1)=Real.cosh (L*Γ) := by ring
  rw [h'] at h
  linarith

/-- Upper bound for the source's localized variational supremum
    (or any smaller one via a shape-density pullback). -/
theorem scoreSup_coefficient {L Γ : ℝ} (hL : 0<L) (hΓ : 0≤Γ) (d : ℕ→ℝ)
    (hd : ∀ p, 0<d p) (hd0 : Tendsto d atTop (𝓝 0)) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ p : ℕ in atTop,
      (p:ℝ)*sSup (scoreValues L Γ p (d p))≤Γ^2+eps := by
  intro eps hε
  let e (p : ℕ) := eps/(2*((p:ℝ)+1))
  have he0 (p : ℕ) : 0<e p := by dsimp [e]; positivity
  have he : Tendsto e atTop (𝓝 0) := by
    have hn : Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hp : Tendsto (fun p : ℕ => (p:ℝ)+1) atTop atTop := hn.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop (hp.const_mul_atTop (show 0<(2:ℝ) by norm_num))
  have hnear (p : ℕ) : ∃ f : LoopDensity L Γ,
      actProb f.law<d p ∧ sSup (scoreValues L Γ p (d p))-e p<f.score p := by
    have hs := scoreValues_nonempty hL.le hΓ (hd p) p
    obtain ⟨_,⟨f,hf,rfl⟩,h⟩ := exists_lt_of_lt_csSup hs
      (sub_lt_self (sSup (scoreValues L Γ p (d p))) (he0 p))
    exact ⟨f,hf,h⟩
  choose f hf using hnear
  have hα : Tendsto (fun p=>actProb (f p).law) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd0
      (Eventually.of_forall (fun p=> (actProb_bounds (f p).law).1))
      (Eventually.of_forall (fun p=> (hf p).1.le))
  have hne : ∀ᶠ p : ℕ in atTop, -(e p)≤(f p).score p := by
    filter_upwards [hd0.eventually_lt_const (show 0<(1:ℝ)/2 by norm_num)] with p hp
    have hb := scoreValues_bddAbove hL hΓ hp.le p
    have h0 : (0:ℝ)≤sSup (scoreValues L Γ p (d p)) :=
      le_csSup hb ⟨staticDensity hL.le hΓ,by simpa [static_activity hL.le hΓ] using hd p,(static_score hL.le hΓ p).symm⟩
    linarith [(hf p).2]
  filter_upwards [LoopDensity.nearmax_upper_coefficient hL hΓ f hα e he hne
    (eps/2) (by positivity)] with p hp
  have he' : (p:ℝ)*e p≤eps/2 := by
    unfold e
    have hh : 0<2*((p:ℝ)+1) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hh).2
    nlinarith
  have hh' := mul_le_mul_of_nonneg_left (show sSup (scoreValues L Γ p (d p)) ≤
    (f p).score p+e p by linarith [(hf p).2]) (Nat.cast_nonneg p)
  nlinarith

end Paper3.UnfrozenUpper
