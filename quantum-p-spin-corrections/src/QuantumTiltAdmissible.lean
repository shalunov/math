module

public import QuantumScoreL2
public import Paper3.NearEnergy
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal
namespace FiniteOrderHelper.QuantumScore
open Paper3 Paper3.Cut Paper3.Lap JumpVariance
open FreeQuantum
attribute [local instance] PiCountable.metricSpace
set_option linter.style.haveILetI false

/-- Density of the actual normalized exponential tilt. This is not a
bounded-score surrogate: finite KL and an integrable exponential suffice. -/
noncomputable def tiltDensity (m : Measure Loop) (g : Loop → ℝ) (w : Loop) : ℝ :=
  Real.exp (g w)/(∫ u, Real.exp (g u) ∂m)

theorem exponential_density {m : Measure Loop} [IsProbabilityMeasure m] {g : Loop → ℝ}
    (hg : Measurable g) (he : Integrable (fun w => Real.exp (g w)) m)
    (hfin : klDiv (m.tilted g) m ≠ ⊤) :
    Density m (tiltDensity m g) ∧
    changeLaw m (tiltDensity m g) = m.tilted g ∧
    entropy m (tiltDensity m g) = (klDiv (m.tilted g) m).toReal := by
  let H := tiltDensity m g
  have hEq : changeLaw m H = m.tilted g := rfl
  letI := isProbabilityMeasure_tilted he
  have hZ : 0 < ∫ w, Real.exp (g w) ∂m := integral_exp_pos he
  have hHm : Measurable H := Real.continuous_exp.measurable.comp hg |>.div_const _
  have hH0 (w : Loop) : 0 ≤ H w := (div_pos (Real.exp_pos _) hZ).le
  have hM : (∫ w, H w ∂m) = 1 := by
    change (∫ w, Real.exp (g w)/(∫ w, Real.exp (g w) ∂m) ∂m)=1
    rw [integral_div,div_self hZ.ne']
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp hfin
  have hrn := rnDeriv_tilted_left_self (μ:=m) hg.aemeasurable
  have heq : llr (m.tilted g) m =ᵐ[m.tilted g] (fun w => Real.log (H w)) := by
    filter_upwards [ha.ae_le hrn] with w hw
    change Real.log (((m.tilted g).rnDeriv m w).toReal) = _
    rw [hw]
    change Real.log (ENNReal.ofReal (H w)).toReal = Real.log (H w)
    rw [ENNReal.toReal_ofReal (hH0 w)]
  have hint : Integrable (fun w => Real.log (H w)) (m.tilted g) := hi.congr heq
  have hInt : Integrable (fun w => H w * Real.log (H w)) m := by
    rw [← hEq,changeLaw,
      integrable_withDensity_iff hHm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      at hint
    simpa only [ENNReal.toReal_ofReal (hH0 _),mul_comm] using hint
  let d : Density m H := ⟨hHm,hH0,hM,hInt⟩
  refine ⟨d,hEq,?_⟩
  rw [toReal_klDiv ha hi,probReal_univ,probReal_univ,add_sub_cancel_right,
    integral_congr_ae heq,←hEq,d.change,entropy]

private theorem sqrt_entropy {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x-1)^2 ≤ x*Real.log x-x+1 := by
  by_cases hz : x=0
  · norm_num [hz]
  have hp : 0<x := lt_of_le_of_ne hx (Ne.symm hz)
  have hs : 0<Real.sqrt x := Real.sqrt_pos.2 hp
  have hsq := Real.sq_sqrt hx
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at hlog
  have he : Real.log x = 2*Real.log (Real.sqrt x) := by
    conv_lhs => rw [← hsq, pow_two, Real.log_mul hs.ne' hs.ne']
    ring
  have hh := mul_le_mul_of_nonneg_left hlog (show 0≤2*x by positivity)
  have hprod : 2*x*((Real.sqrt x)⁻¹-1) = 2*Real.sqrt x-2*x := by
    rw [mul_sub]
    have heq : 2*x*(Real.sqrt x)⁻¹ = 2*Real.sqrt x := by
      calc
        _ = 2 * (Real.sqrt x)^2 * (Real.sqrt x)⁻¹ :=
          congrArg (fun u : ℝ => 2*u*(Real.sqrt x)⁻¹) hsq.symm
        _ = _ := by field_simp [hs.ne']
    rw [heq,mul_one]
  rw [hprod] at hh
  rw [he]
  nlinarith only [hsq,hh]

private theorem density_point {x s : ℝ} (hx : 0≤x) (hs : 0<s) :
    |x-1| ≤ s*(x*Real.log x-x+1)+(x+1)/(2*s) := by
  let z := Real.sqrt x
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hsq : z^2=x := Real.sq_sqrt hx
  have hab : |x-1| = |z-1| * (z+1) := by
    rw [show x-1=(z-1)*(z+1) by nlinarith only [hsq],abs_mul,
      abs_of_nonneg (show 0≤z+1 by positivity)]
  have hu : 0≤2*s := by positivity
  have hY : |z-1| * (z+1) ≤ s*(z-1)^2+(x+1)/(2*s) := by
    have hT := sq_nonneg (2*s* |z-1| -(z+1))
    have habsq := sq_abs (z-1)
    have hsSq : (z+1)^2 ≤ 2*(x+1) := by nlinarith only [hsq,sq_nonneg (z-1)]
    have hdiv : (x+1)/(2*s)*(2*s)=x+1 := div_mul_cancel₀ _ (ne_of_gt (by positivity))
    have hTm : (2*s* |z-1| -(z+1))^2 =
        (2*s)^2*(z-1)^2-4*s* |z-1|  * (z+1)+(z+1)^2 := by
      calc
        _ = (2*s)^2* |z-1| ^2-4*s* |z-1|  * (z+1)+(z+1)^2 := by ring
        _ = _ := by rw [habsq]
    rw [hTm] at hT
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<2*s by positivity)
    rw [add_mul,hdiv]
    nlinarith only [hT,hsSq]
  rw [hab]
  exact hY.trans (add_le_add (mul_le_mul_of_nonneg_left (sqrt_entropy hx) hs.le) (le_refl _))

/-- Elementary Hellinger/Young estimate for the exact Pass 5 density. Its
free scale avoids an extra square-root moment lemma. -/
theorem density_l1 {m : Measure Loop} [IsProbabilityMeasure m] {H : Loop → ℝ}
    (d : Density m H) {s : ℝ} (hs : 0 < s) :
    (∫ w, |H w-1| ∂m) ≤ s*entropy m H+1/s := by
  have hi := d.int.sub (integrable_const (1:ℝ))
  have hL : Integrable (fun w => |H w-1|) m := hi.abs
  have hb : Integrable (fun w => H w*Real.log (H w)-H w) m := d.fin.sub d.int
  have hlog : Integrable (fun w => s*(H w*Real.log (H w)-H w+1)) m :=
    (hb.add (integrable_const (1:ℝ))).const_mul s
  have hd : Integrable (fun w => (H w+1)/(2*s)) m :=
    (d.int.add (integrable_const (1:ℝ))).div_const (2*s)
  have hh := integral_mono hL (hlog.add hd) (fun w => density_point (d.nn w) hs)
  refine hh.trans_eq ?_
  change (∫ w, s*(H w*Real.log (H w)-H w+1)+(H w+1)/(2*s) ∂m) = _
  rw [integral_add hlog hd,integral_const_mul,integral_div,
    integral_add hb (integrable_const _),
    integral_sub d.fin d.int,integral_add d.int (integrable_const _),
    integral_const,probReal_univ,smul_eq_mul,one_mul,d.mass,sub_add_cancel,
    entropy,show (1:ℝ)+1=2 by norm_num]
  congr 1
  field_simp

/-- A single L1 radius controls all of the actual coded bounded-Lipschitz
tests, without replacing their code or reference law. -/
theorem fits_of_l1 {m : Measure Loop} [IsProbabilityMeasure m] {H : Loop → ℝ}
    (d : Density m H) {r u : ℝ} (hu : u<r)
    (h : (∫ w, |H w-1| ∂m) ≤ u) : Fits m (changeLaw m H) r := by
  letI := d.prob
  refine ⟨u,hu,?_⟩
  intro f hf
  let g := f ∘ code
  have hg : Measurable g := hf.2.continuous.measurable.comp code_meas
  have hb (w : Loop) : |g w| ≤ 1 := hf.1 _
  have hi : Integrable g m := (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hb w)
  have hj : Integrable (fun w => H w*g w) m := d.int.mono'
    (d.meas.mul hg).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (d.nn w)]
      simpa using mul_le_mul_of_nonneg_left (hb w) (d.nn w))
  have hm (w : Loop) : H w*g w-g w=(H w-1)*g w := by ring
  change |avg (changeLaw m H) g-avg m g|≤u
  rw [avg,avg,probReal_univ,probReal_univ,div_one,div_one,d.change,←integral_sub hj hi]
  simp_rw [hm]
  refine abs_integral_le_integral_abs.trans ((integral_mono ?_ (d.int.sub (integrable_const (1:ℝ))).abs ?_).trans h)
  · have := (hj.sub hi).abs
    simpa only [Pi.sub_apply,hm] using this
  · intro w
    change |(H w-1)*g w| ≤ |H w-1|
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hb w) (abs_nonneg (H w-1))

/-- The real width is strictly smaller than the lower allowance of ANY
Pass 5 shrinking radius, not a newly chosen smaller ball. -/
theorem fits_eventually_from_entropy {m : Measure Loop} [IsProbabilityMeasure m]
    {b : ℕ → ℝ} (hb : Shrinks b) {H : ℕ → Loop → ℝ} {K : ℝ} (hK : 0≤K)
    (h : ∀ᶠ p : ℕ in atTop, Density m (H p) ∧ entropy m (H p) ≤ K/(p:ℝ)^2) :
    ∀ᶠ p : ℕ in atTop, Fits m (changeLaw m (H p)) (b p) := by
  have hS : Tendsto (fun p : ℕ => Real.sqrt (p:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hh : ∀ᶠ p : ℕ in atTop, K+2 ≤ Real.sqrt (p:ℝ) := (tendsto_atTop.1 hS) _
  filter_upwards [h,hh,eventually_gt_atTop (0:ℕ)] with p hp hlarge hp0
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp0
  have hsq := Real.sq_sqrt hp'.le
  have hsp := Real.sqrt_pos.2 hp'
  refine fits_of_l1 hp.1 (u:=(K+1)/(p:ℝ)) ?_ ?_
  · apply lt_of_lt_of_le _ (hb.2.2 p).2
    apply (div_lt_div_iff₀ hp' hsp).mpr
    rw [one_mul]
    have hh' : K+1 < Real.sqrt (p:ℝ) := by linarith only [hlarge]
    calc
      _ < Real.sqrt (p:ℝ)*Real.sqrt (p:ℝ) := mul_lt_mul_of_pos_right hh' hsp
      _ = (p:ℝ) := Real.mul_self_sqrt hp'.le
  · refine (density_l1 hp.1 hp').trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hp.2 hp'.le) (le_refl _)).trans_eq ?_
    field_simp

noncomputable def centeredScore (β Γ : ℝ) (p : ℕ) (w : Loop) : ℝ :=
  score β Γ p w - ∫ u, score β Γ p u ∂(μ β Γ)

lemma score_nonpositive (β Γ : ℝ) (hβ : 0≤β) (p : ℕ) (w : Loop) : score β Γ p w ≤ 0 := by
  unfold score
  refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) ?_
  rw [intervalIntegral.integral_of_le (by positivity : 0≤β/2)]
  exact integral_nonneg fun r => mul_nonneg (pow_nonneg (c_pos β Γ r).le _) (F_nonneg _ _ _)

theorem centered_score_exp_integrable {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) (p : ℕ) :
    Integrable (fun w => Real.exp (centeredScore β Γ p w)) (μ β Γ) := by
  letI := free_prob hβ.le hΓ.le
  refine (integrable_const (Real.exp (-(∫ u, score β Γ p u ∂(μ β Γ))))).mono'
    (Real.continuous_exp.measurable.comp ((score_meas β Γ p).sub_const _)).aestronglyMeasurable ?_
  exact ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by unfold centeredScore; linarith [score_nonpositive β Γ hβ.le p w])

/-- Reuse the actual normalized jump envelope at fixed β,Γ. -/
theorem centered_score_KL {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ p : ℕ in atTop,
      klDiv ((μ β Γ).tilted (centeredScore β Γ p)) (μ β Γ) ≠ ⊤ ∧
      (klDiv ((μ β Γ).tilted (centeredScore β Γ p)) (μ β Γ)).toReal ≤ K/(p:ℝ)^2 := by
  let C := 1/(kzero β Γ)^2+β^2/2
  let K := ∫ w, (C*(J w+∫ u, J u ∂(μ β Γ)))^2 *
    Real.exp (C*(J w+∫ u, J u ∂(μ β Γ))) ∂(μ β Γ)
  have hC : 0≤C := by dsimp [C]; positivity
  have hD (p : ℕ) (hp : 1≤p) : ∀ᵐ w ∂(μ β Γ), |(p:ℝ)*score β Γ p w|≤C*J w := by
    by_cases H : 2≤p
    · filter_upwards [score_scaled_dom hβ hΓ H] with w hw
      have hJ : 0≤J w := by unfold J; positivity
      exact hw.trans (mul_le_mul_of_nonneg_right
        (by dsimp [C]; exact le_add_of_nonneg_right (by positivity)) hJ)
    · have He : p=1 := by omega
      subst p
      filter_upwards [score_early_bound hβ hΓ 1] with w hw
      have hJ : 0≤J w := by unfold J; positivity
      have hcoeff : β^2/2≤C := by
        dsimp [C]
        have h : 0≤1/(kzero β Γ)^2 := by positivity
        linarith
      simpa only [Nat.cast_one,one_mul] using hw.trans
        (mul_le_mul_of_nonneg_right (by simpa using hcoeff) hJ)
  exact ⟨K, integral_nonneg (fun _ => by positivity),
    (QuantumLocal.physical_cumulant_from_L2 hβ.le hΓ.le (kappa_pos hβ hΓ)
      hC (score β Γ) (score_meas β Γ) (score_integrable hβ hΓ) hD
      (scaled_score_memLp hβ hΓ) (target_memLp hβ.le hΓ.le) (physical_score_L2 hβ hΓ)).2⟩

theorem exact_tilt_fits {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) {b : ℕ → ℝ}
    (hb : Shrinks b) :
    ∃ H : ℕ → Loop → ℝ, ∃ K : ℝ, 0≤K ∧ ∀ᶠ p : ℕ in atTop,
      Density (μ β Γ) (H p) ∧
      Fits (μ β Γ) (changeLaw (μ β Γ) (H p)) (b p) ∧
      changeLaw (μ β Γ) (H p) = (μ β Γ).tilted (centeredScore β Γ p) ∧
      entropy (μ β Γ) (H p) ≤ K/(p:ℝ)^2 := by
  let m := μ β Γ
  letI := free_prob hβ.le hΓ.le
  let H := fun p => tiltDensity m (centeredScore β Γ p)
  obtain ⟨K,hK,hKL⟩ := centered_score_KL hβ hΓ
  have hh : ∀ᶠ p : ℕ in atTop, Density m (H p) ∧
        changeLaw m (H p) = m.tilted (centeredScore β Γ p) ∧ entropy m (H p) ≤ K/(p:ℝ)^2 := by
    filter_upwards [hKL] with p hp
    obtain ⟨hd,he,hE⟩ := exponential_density ((score_meas β Γ p).sub_const _)
      (centered_score_exp_integrable hβ hΓ p) hp.1
    exact ⟨hd,he,hE.trans_le hp.2⟩
  have hw := fits_eventually_from_entropy hb hK (hh.mono fun _ hp => ⟨hp.1,hp.2.2⟩)
  exact ⟨H,K,hK,(hh.and hw).mono fun _ h => ⟨h.1.1,h.2,h.1.2⟩⟩

end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.exponential_density
#print axioms FiniteOrderHelper.QuantumScore.density_l1
#print axioms FiniteOrderHelper.QuantumScore.fits_of_l1
#print axioms FiniteOrderHelper.QuantumScore.fits_eventually_from_entropy
#print axioms FiniteOrderHelper.QuantumScore.centered_score_exp_integrable
#print axioms FiniteOrderHelper.QuantumScore.centered_score_KL
#print axioms FiniteOrderHelper.QuantumScore.exact_tilt_fits
