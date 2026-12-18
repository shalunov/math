module

public import QuantumActionControls
public import QuantumIntegratedTaylor

@[expose] public section

open MeasureTheory Set Filter InformationTheory
open scoped ENNReal
namespace FiniteOrderHelper.QuantumScore
open FreeQuantum JumpVariance
open Paper3.FreePair.Circle

/-- Actual square-time action minus its exact linearization on the entropy
tube. The error is the physical O(D/√p + D^(3/2)) remainder of §5. -/
theorem physical_action_taylor {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν]
    (hfin : klDiv ν (μ β Γ) ≠ ⊤) (hsmall : (klDiv ν (μ β Γ)).toReal ≤ 1)
    (n : ℕ) (hn : 2≤n) (K : ℝ)
    (hpd : ((n:ℝ)+2)*(klDiv ν (μ β Γ)).toReal ≤ K) :
    let p : ℝ := (n:ℝ)+2
    let a : ℝ := kzero β Γ*p/2
    let D := (klDiv ν (μ β Γ)).toReal
    let C₁ := 2*(1+2*(∫ w, (J w)^2*Real.exp (J w) ∂(μ β Γ)))
    let C₂ := 2+4*Real.sqrt (κ β Γ)
    |lawAction β (n+2) ν-lawAction β (n+2) (μ β Γ)-
      ((∫ w, score β Γ (n+2) w ∂ν)-(∫ w, score β Γ (n+2) w ∂(μ β Γ)))| ≤
      (1:ℝ)/2* (p*((n:ℝ)+1)/2*Real.exp (16*K)*C₁*C₂)*
      (D*(Real.sqrt p/a^3+1/(2*Real.sqrt p*a^2)) + D*Real.sqrt D/a^2) := by
  letI := free_prob hβ.le hΓ.le
  let S := Ioc 0 (β/2)
  let τ : Measure ℝ := volume.restrict (Icc 0 β)
  let σ : Measure ℝ := volume.restrict S
  let p : ℝ := (n:ℝ)+2
  let D := (klDiv ν (μ β Γ)).toReal
  let C₁ := 2*(1+2*(∫ w, (J w)^2*Real.exp (J w) ∂(μ β Γ)))
  let C₂ := 2+4*Real.sqrt (κ β Γ)
  let y : ℝ → ℝ := c β Γ
  let x : ℝ×ℝ → ℝ := fun z =>
    if z.2∈Icc 0 β then lawCorr ν (z.2,shifted β z.1 z.2) else y z.1
  let F₁ : ℝ×ℝ → ℝ := fun z => x z^(n+2)
  let F₂ : ℝ×ℝ → ℝ := fun z => y z.1^(n+2)
  let F₃ : ℝ×ℝ → ℝ := fun z => p*y z.1^(n+1)*(x z-y z.1)
  let R : ℝ → ℝ := fun r => ∫ t, F₁ (r,t)-F₂ (r,t)-F₃ (r,t) ∂τ
  have hy : Measurable y := (continuous_iff_continuousAt.mpr (fun r => (deriv_c β Γ r).continuousAt)).measurable
  have hx : Measurable x :=
    Measurable.ite (measurable_snd measurableSet_Icc)
      ((lawCorr_meas ν).comp (measurable_snd.prodMk (circle_meas β))) (hy.comp measurable_fst)
  have hAgree (r t : ℝ) (ht : t∈Icc 0 β) : x (r,t)=QuantumLocal.qcorr β r ν t := by
    unfold x
    rw [if_pos ht,lawCorr_shift]
  have hC₁ : 0≤C₁ := by
    have h : 0≤∫ w, (J w)^2*Real.exp (J w) ∂(μ β Γ) := integral_nonneg fun _ => by positivity
    dsimp [C₁]
    linarith
  have hC₂ : 0≤C₂ := by dsimp [C₂]; positivity
  have hYabs (r : ℝ) (hr : r∈S) : |y r|≤1 := by
    rw [show y r=c β Γ r by rfl,abs_of_nonneg (c_pos _ _ _).le]
    apply (c_exp_upper hβ hΓ (Ioc_subset_Icc_self hr)).trans
    have hn := mul_nonneg (mul_nonneg (by norm_num : 0≤(2:ℝ)) (kzero_pos hβ hΓ).le) hr.1.le
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 hn)
  have hcx (r : ℝ) (hr : r∈S) (t : ℝ) : |x (r,t)|≤1 ∧ |y r|≤1 := by
    refine ⟨?_,hYabs r hr⟩
    unfold x
    split
    · exact lawCorr_abs ν _
    · exact hYabs r hr
  have hctrl (r : ℝ) (hr : r∈S) (t : ℝ) :
      |x (r,t)-y r| ≤ C₂*(Real.sqrt r*Real.sqrt D+D) ∧
      (16*D < kzero β Γ*r → max |x (r,t)| |y r| ≤ Real.exp (-(kzero β Γ*r))) := by
    by_cases ht : t∈Icc 0 β
    · rw [hAgree r t ht]
      exact (physical_correlation_controls hβ hΓ hr ht ν hfin).2.2
    · have he : x (r,t)=y r := if_neg ht
      rw [he,sub_self,abs_zero,max_self,show y r=c β Γ r from rfl,abs_of_nonneg (c_pos _ _ _).le]
      refine ⟨by positivity,fun _ => (c_exp_upper hβ hΓ (Ioc_subset_Icc_self hr)).trans ?_⟩
      apply Real.exp_le_exp.2
      have hh := mul_nonneg (kzero_pos hβ hΓ).le hr.1.le
      nlinarith only [hh]
  have hhL (r : ℝ) (hr : r∈S) : (∫ t, |x (r,t)-y r| ∂τ) ≤ C₁*r*Real.sqrt D := by
    have hg := QuantumLocal.integrated_actual_eq7 hβ hΓ.le ⟨hr.1.le,hr.2.trans (by linarith)⟩ ν hfin hsmall
    have he : (∫ t, |x (r,t)-y r| ∂τ) =
        ∫ t in Icc 0 β, |QuantumLocal.qcorr β r ν t-QuantumLocal.qcorr β r (μ β Γ) t| := by
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      rw [hAgree r t ht]
      change |QuantumLocal.qcorr β r ν t-c β Γ r| = _
      rw [actual_free_corr_shift hΓ.le ⟨hr.1.le,hr.2.trans (by linarith)⟩ ht]
    rw [he]
    simpa only [C₁,D,mul_assoc,mul_left_comm,mul_comm] using hg
  have hT := QuantumLocal.integrated_taylor_bound τ measurableSet_Ioc Ioc_subset_Ioi_self x y
     hx hy n hn D (kzero β Γ) K C₁ C₂ ENNReal.toReal_nonneg (kzero_pos hβ hΓ) hpd hC₁ hC₂
     hcx (fun r hr t => by simpa only [neg_mul] using (hctrl r hr t).2) (fun r hr t => (hctrl r hr t).1) hhL
  have hP : 0≤p := by dsimp [p]; positivity
  have hI (f : ℝ×ℝ → ℝ) (hf : Measurable f) (B : ℝ)
      (hB : ∀ r∈S, ∀ t, |f (r,t)|≤B) : Integrable f (σ.prod τ) := by
    refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hf.norm measurable_const)).2
    exact (ae_restrict_mem measurableSet_Ioc).mono
      (fun r hr => ae_of_all _ (fun t => by simpa only [Real.norm_eq_abs] using hB r hr t))
  have hFi₁ : Integrable F₁ (σ.prod τ) :=
    hI F₁ (hx.pow_const _) 1 (fun r hr t => by
      rw [show F₁ (r,t)=x (r,t)^(n+2) by rfl,abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hcx r hr t).1)
  have hFi₂ : Integrable F₂ (σ.prod τ) :=
    hI F₂ ((hy.comp measurable_fst).pow_const _) 1 (fun r hr t => by
      rw [show F₂ (r,t)=y r^(n+2) by rfl,abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hcx r hr t).2)
  have hFi₃ : Integrable F₃ (σ.prod τ) :=
    hI F₃ ((((hy.comp measurable_fst).pow_const _).const_mul p).mul
      (hx.sub (hy.comp measurable_fst))) (2*p) (fun r hr t => by
      rw [show F₃ (r,t)=p*y r^(n+1)*(x (r,t)-y r) by rfl,abs_mul,abs_mul,
        abs_of_nonneg hP,abs_pow]
      have h := hcx r hr t
      have hpw : |y r|^(n+1)≤1 := pow_le_one₀ (abs_nonneg _) h.2
      have hd : |x (r,t)-y r|≤2 := by linarith only [(abs_sub _ _).trans (add_le_add h.1 h.2)]
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left hpw hP) hd
        (abs_nonneg _) (show 0≤p*1 by positivity)
      simpa [mul_comm] using hh)
  have hR : (∫ r in S, R r) =
      (∫ r in S, ∫ t, F₁ (r,t) ∂τ) - (∫ r in S, ∫ t, F₂ (r,t) ∂τ) -
      (∫ r in S, ∫ t, F₃ (r,t) ∂τ) := by
    have hb (j : ℝ×ℝ → ℝ) (hj : Integrable j (σ.prod τ)) :
        ∀ᵐ r ∂σ, Integrable (fun t => j (r,t)) τ := hj.prod_right_ae
    have h := integral_congr_ae (μ:=σ) <| by
      filter_upwards [hb F₁ hFi₁,hb F₂ hFi₂,hb F₃ hFi₃] with r h1 h2 h3
      show R r = (∫ t, F₁ (r,t) ∂τ)-(∫ t, F₂ (r,t) ∂τ)-(∫ t, F₃ (r,t) ∂τ)
      dsimp [R]
      have hs := integral_sub (h1.sub h2) h3
      simp only [Pi.sub_apply] at hs
      rw [integral_sub h1 h2] at hs
      simpa only [Pi.sub_apply] using hs
    rw [h]
    have hs := integral_sub (hFi₁.integral_prod_left.sub hFi₂.integral_prod_left) hFi₃.integral_prod_left
    simp only [Pi.sub_apply] at hs
    rw [integral_sub hFi₁.integral_prod_left hFi₂.integral_prod_left] at hs
    simpa only [Pi.sub_apply] using hs
  have hA1 : lawAction β (n+2) ν = (1:ℝ)/2*(∫ r in S, ∫ t, F₁ (r,t) ∂τ) := by
    rw [lawAction_fold ν hβ.le]
    rw [integral_Icc_eq_integral_Ioc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    exact congrArg (fun z : ℝ => z^(n+2)) (hAgree r t ht).symm
  have hA2 : lawAction β (n+2) (μ β Γ) = (1:ℝ)/2*(∫ r in S, ∫ t, F₂ (r,t) ∂τ) := by
    rw [lawAction_fold (μ β Γ) hβ.le,integral_Icc_eq_integral_Ioc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    exact congrArg (fun z : ℝ => z^(n+2)) (actual_free_corr_shift hΓ.le ⟨hr.1.le,hr.2.trans (by linarith)⟩ ht)
  have hA3 : (∫ w, score β Γ (n+2) w ∂ν)-(∫ w, score β Γ (n+2) w ∂(μ β Γ)) =
      (1:ℝ)/2*(∫ r in S, ∫ t, F₃ (r,t) ∂τ) := by
    rw [←actual_first_variation hβ hΓ (n+2) ν,integral_Icc_eq_integral_Ioc]
    have h' (r : ℝ) : (∫ t, F₃ (r,t) ∂τ) =
        ∫ t in Icc 0 β, p*c β Γ r^(n+1)*(QuantumLocal.qcorr β r ν t-c β Γ r) := by
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      dsimp [F₃,y]
      rw [hAgree r t ht]
    simp_rw [h',integral_const_mul]
    rw [show (n+2-1:ℕ)=n+1 by omega,Nat.cast_add,Nat.cast_ofNat]
    have h : ∀ r, p*c β Γ r^(n+1)*(∫ t in Icc 0 β, QuantumLocal.qcorr β r ν t-c β Γ r) =
        p*(c β Γ r^(n+1)*(∫ t in Icc 0 β, QuantumLocal.qcorr β r ν t-c β Γ r)) := fun _ => by ring
    simp_rw [h,integral_const_mul]
    dsimp [p]
    ring
  rw [hA1,hA2,hA3,←mul_sub,←mul_sub,←hR,abs_mul,show |(1:ℝ)/2|=1/2 by norm_num]
  simpa only [R,F₁,F₂,F₃,C₁,C₂,D,p,S,mul_assoc] using mul_le_mul_of_nonneg_left hT.2 (show 0≤(1:ℝ)/2 by norm_num)

end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.physical_action_taylor
