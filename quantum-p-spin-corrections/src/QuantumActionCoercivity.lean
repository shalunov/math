module

public import QuantumActionControls
public import QuantumTaylorMoments

@[expose] public section

open MeasureTheory Set Filter InformationTheory
open scoped ENNReal
namespace FiniteOrderHelper.QuantumScore
open FreeQuantum JumpVariance
open Paper3.FreePair.Circle

noncomputable def variationConstant (β Γ : ℝ) :=
  2*(1+2*(∫ w, (J w)^2*Real.exp (J w) ∂(μ β Γ)))

lemma variationConstant_pos (β Γ : ℝ) : 0<variationConstant β Γ := by
  have h : 0≤∫ w, (J w)^2*Real.exp (J w) ∂(μ β Γ) :=
    integral_nonneg fun _ => by positivity
  unfold variationConstant
  linarith

/-- Actual first-order pressure action bound of FiniteOrder lines 405–415.
The boundary layer is integrated directly; no separate measure estimate
for its bad times is needed. -/
theorem physical_action_first_bound {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν]
    (hfin : klDiv ν (μ β Γ) ≠ ⊤) (hsmall : (klDiv ν (μ β Γ)).toReal≤1)
    (p : ℕ) (hp : 2≤p) :
    let D := (klDiv ν (μ β Γ)).toReal
    let C := 16*variationConstant β Γ/(kzero β Γ)^2
    |lawAction β p ν-lawAction β p (μ β Γ)| ≤ C*Real.sqrt D/(p:ℝ)+C*(D*Real.sqrt D) := by
  letI := free_prob hβ.le hΓ.le
  let D := (klDiv ν (μ β Γ)).toReal
  let k := kzero β Γ
  let P : ℝ := p
  let a : ℝ := k*((p-1:ℕ):ℝ)
  let C₁ := variationConstant β Γ
  let C := 16*C₁/k^2
  let τ : Measure ℝ := volume.restrict (Icc 0 β)
  let S := Ioc 0 (β/2)
  let W : ℝ×ℝ → ℝ := fun z => lawCorr ν (z.2,shifted β z.1 z.2)
  let H (r : ℝ) := ∫ t, W (r,t)^p-c β Γ r^p ∂τ
  have hD : 0≤D := ENNReal.toReal_nonneg
  have hk : 0<k := kzero_pos hβ hΓ
  have hP : 0<P := by dsimp [P]; exact_mod_cast (by omega : 0<p)
  have ha : 0<a := by
    dsimp [a]; exact mul_pos hk (by exact_mod_cast (by omega : 0<p-1))
  have hC₁ : 0<C₁ := variationConstant_pos _ _
  have hWm : Measurable W := (lawCorr_meas ν).comp (measurable_snd.prodMk (circle_meas β))
  have hcm : Measurable (c β Γ) :=
    (continuous_iff_continuousAt.mpr (fun r => (deriv_c β Γ r).continuousAt)).measurable
  have hHm : Measurable H :=
    ((hWm.pow_const _).sub ((hcm.comp measurable_fst).pow_const _)).stronglyMeasurable.integral_prod_right'.measurable
  have hW (r t : ℝ) : |W (r,t)^p|≤1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (lawCorr_abs ν _)
  have hc (r : ℝ) (hr : r∈S) : |c β Γ r^p|≤1 := by
    have Hc := c_exp_upper hβ hΓ (Ioc_subset_Icc_self hr)
    have hE := Real.exp_le_one_iff.2 (show -(2*k*r)≤0 from
      neg_nonpos.2 (mul_nonneg (mul_nonneg (by norm_num) hk.le) hr.1.le))
    rw [abs_pow,abs_of_nonneg (c_pos _ _ _).le]
    exact pow_le_one₀ (c_pos _ _ _).le (Hc.trans hE)
  have hfirstInt : IntegrableOn (fun r => ∫ t, W (r,t)^p ∂τ) S := by
    have hJ : Integrable (fun z : ℝ×ℝ => W z^p) ((volume.restrict S).prod τ) :=
      (integrable_const 1).mono' (hWm.pow_const p).aestronglyMeasurable
        (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hW z.1 z.2)
    exact hJ.integral_prod_left
  have hsecondInt : IntegrableOn (fun r => ∫ _t, c β Γ r^p ∂τ) S := by
    have hJ : IntegrableOn (fun r => c β Γ r^p) S :=
      (integrable_const 1).mono' (hcm.pow_const _).aestronglyMeasurable
       ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => by simpa only [Real.norm_eq_abs] using hc r hr)
    simp_rw [integral_const,smul_eq_mul]
    exact hJ.const_mul (τ.real univ)
  have hAction : lawAction β p ν-lawAction β p (μ β Γ) = (1:ℝ)/2*(∫ r in S, H r) := by
    rw [lawAction_fold ν hβ.le,lawAction_fold (μ β Γ) hβ.le]
    simp_rw [integral_Icc_eq_integral_Ioc (x:=0) (y:=β/2)]
    have h1 : (∫ r in S, ∫ t, W (r,t)^p ∂τ) =
        ∫ r in S, ∫ t in Icc 0 β, (QuantumLocal.qcorr β r ν t)^p := by
      simp_rw [W,lawCorr_shift,τ]
    have h2 : (∫ r in S, ∫ _t, c β Γ r^p ∂τ) =
        ∫ r in S, ∫ t in Icc 0 β, (QuantumLocal.qcorr β r (μ β Γ) t)^p := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun r hr => ?_)
      refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
      exact congrArg (fun z : ℝ => z^p)
        (actual_free_corr_shift hΓ.le ⟨hr.1.le,hr.2.trans (by linarith)⟩ ht).symm
    rw [←h1,←h2,←mul_sub,←integral_sub hfirstInt hsecondInt]
    congr 1
    apply integral_congr_ae
    filter_upwards with r
    unfold H
    have hi : Integrable (fun t => W (r,t)^p) τ :=
      (integrable_const 1).mono'
        (((hWm.comp (measurable_const.prodMk measurable_id)).pow_const _).aestronglyMeasurable)
        (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hW r t)
    exact (integral_sub hi (integrable_const _)).symm
  let stepFlag (r : ℝ) := if k*r≤16*D then (1:ℝ) else 0
  let M (r : ℝ) := C₁*Real.sqrt D * (P*(r*Real.exp (-(a*r))) +(2/k)*stepFlag r)
  have hpoint (r : ℝ) (hr : r∈S) : |H r|≤M r := by
    have hr' : r∈Icc 0 β := ⟨hr.1.le,hr.2.trans (by linarith)⟩
    let b := P*Real.exp (-(a*r)) + if k*r≤16*D then 2/(k*r) else 0
    have hb : 0≤b := by
      have hBase : 0≤P*Real.exp (-(a*r)) := mul_nonneg hP.le (Real.exp_pos _).le
      dsimp [b]
      split
      · exact add_nonneg hBase (div_nonneg (by norm_num) (mul_nonneg hk.le hr.1.le))
      · exact add_nonneg hBase le_rfl
    let f : ℝ → ℝ := fun t => QuantumLocal.qcorr β r ν t-c β Γ r
    have hf : Measurable f := by
      dsimp [f]
      simp_rw [←lawCorr_shift]
      exact ((lawCorr_meas ν).comp (measurable_id.prodMk
        ((circle_meas β).comp (measurable_const.prodMk measurable_id)))).sub measurable_const
    have hfI : Integrable (fun t => |f t|) τ := 
      (integrable_const 2).mono' (continuous_abs.measurable.comp hf).aestronglyMeasurable
        (ae_of_all _ fun t => by
          rw [Real.norm_eq_abs,abs_abs]
          dsimp [f]
          rw [←lawCorr_shift]
          have h1 := lawCorr_abs ν (t,shifted β r t)
          have h2 := hc r hr
          rw [abs_pow] at h2
          have hreal : |c β Γ r|≤1 := by
            have H := c_exp_upper hβ hΓ (Ioc_subset_Icc_self hr)
            rw [abs_of_nonneg (c_pos β Γ r).le]
            refine H.trans (Real.exp_le_one_iff.2 ?_)
            have hh := hr.1
            exact neg_nonpos.2 (mul_nonneg (mul_nonneg (by norm_num) hk.le) hh.le)
          exact (abs_sub _ _).trans (by linarith only [h1,hreal]))
    have hΔ := QuantumLocal.integrated_actual_eq7 hβ hΓ.le hr' ν hfin hsmall
    have hat : (∫ t, |f t| ∂τ) =
        ∫ t in Icc 0 β, |QuantumLocal.qcorr β r ν t-QuantumLocal.qcorr β r (μ β Γ) t| := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp [f]
      rw [actual_free_corr_shift hΓ.le hr' ht]
    have hMul : b*(∫ t, |f t| ∂τ) ≤ b*(C₁*r*Real.sqrt D) :=
      mul_le_mul_of_nonneg_left
        (by rw [hat]; simpa only [C₁,variationConstant,D,mul_comm,mul_left_comm,mul_assoc] using hΔ) hb
    have hEq : b*(C₁*r*Real.sqrt D) = M r := by
      by_cases g : k*r≤16*D
      · dsimp [b,M,stepFlag]
        rw [if_pos g,if_pos g]
        have hr0 := hr.1
        field_simp [hk.ne',hr0.ne']
        <;> ring
      · dsimp [b,M,stepFlag]
        rw [if_neg g,if_neg g]
        ring
    refine abs_integral_le_integral_abs.trans ?_
    have hI := integral_mono_of_nonneg (μ:=τ)
      (f:=fun t => |W (r,t)^p-c β Γ r^p|) (ae_of_all _ fun _ => abs_nonneg _)
      (hfI.const_mul b) ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by
        have hh := physical_first_order_bound hβ hΓ hr ht ν hfin p (by omega)
        simpa only [b,a,P,k,D,W,lawCorr_shift,f,mul_assoc] using hh)
    rw [integral_const_mul] at hI
    exact hI.trans (hMul.trans_eq hEq)
  have hStep : stepFlag =ᵐ[volume.restrict (Ioi 0)]
        (Ioc 0 (16*D/k)).indicator (fun _ : ℝ => (1:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have he : r∈Ioc (0:ℝ) (16*D/k) ↔ k*r≤16*D := by
      simp only [mem_Ioc,mem_Ioi.mp hr,true_and]
      rw [le_div_iff₀ hk,mul_comm]
    change (if k*r≤16*D then (1:ℝ) else 0) = _
    by_cases H : k*r≤16*D
    · rw [if_pos H,indicator_of_mem (he.2 H)]
    · rw [if_neg H,indicator_of_notMem (fun h => H (he.1 h))]
  have hE : IntegrableOn (fun r : ℝ => r*Real.exp (-(a*r))) (Ioi 0) :=
    (QuantumLocal.integer_moment_integrable ha 1).congr (ae_of_all _ fun r => by simp)
  have hInd : IntegrableOn stepFlag (Ioi 0) := by
    have hi : Integrable (fun r : ℝ => (Ioc 0 (16*D/k)).indicator (fun _ => (1:ℝ)) r)
         (volume.restrict (Ioi 0)) := by
      change Integrable ((Ioc 0 (16*D/k)).indicator (fun _ : ℝ => (1:ℝ))) _
      rw [integrable_indicator_iff measurableSet_Ioc]
      change Integrable (fun _ : ℝ => (1:ℝ)) ((volume.restrict (Ioi 0)).restrict (Ioc 0 (16*D/k)))
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
      exact integrable_const _
    exact hi.congr hStep.symm
  have hMInt : IntegrableOn M (Ioi 0) :=
    (((hE.const_mul P).add (hInd.const_mul (2/k))).const_mul (C₁*Real.sqrt D)).congr
      (ae_of_all _ fun _ => rfl)
  have hS : S ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hN : ∀ᵐ r ∂volume.restrict (Ioi 0), 0≤M r :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
      have hr0 : 0≤r := hr.le
      have hI : 0≤stepFlag r := by unfold stepFlag; split <;> norm_num
      dsimp [M]; positivity
  have hI : |∫ r in S, H r|≤ ∫ r in Ioi 0, M r :=
    abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (hMInt.mono_set hS)
        ((ae_restrict_mem measurableSet_Ioc).mono hpoint)).trans
        (setIntegral_mono_set hMInt hN (ae_of_all _ hS)))
  have hMval : (∫ r in Ioi 0, M r)= C₁*Real.sqrt D * (P/a^2 + (2/k)*(16*D/k)) := by
    have hEint : (∫ r : ℝ in Ioi 0, r*Real.exp (-(a*r))) = 1/a^2 := by
      have H := QuantumLocal.integer_moment ha 1
      simpa only [pow_one,Nat.factorial_one,Nat.cast_one,mul_one,div_pow,one_pow] using H
    have hIndInt : (∫ r in Ioi 0, stepFlag r) = 16*D/k := by
      rw [integral_congr_ae hStep,setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr Ioc_subset_Ioi_self, setIntegral_const,smul_eq_mul,
        Real.volume_real_Ioc_of_le (by positivity : 0≤16*D/k),sub_zero,mul_one]
    unfold M
    rw [integral_const_mul,integral_add (hE.const_mul P) (hInd.const_mul (2/k)),
      integral_const_mul,integral_const_mul,hEint,hIndInt]
    ring
  have hpa : P/a^2 ≤ 4/(k^2*P) := by
    have hh := p_cast_sub_half hp
    have hpow := pow_le_pow_left₀ (show 0≤P/2 by positivity) hh 2
    have hnm : 0<((p-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0<p-1)
    have h1 : P^2 / ((p-1:ℕ):ℝ)^2 ≤ 4 :=
      (div_le_iff₀ (sq_pos_of_pos hnm)).2 (by nlinarith only [hpow])
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0≤1/(k^2*P) by positivity)
    have H : (1/(k^2*P))*(P^2/((p-1:ℕ):ℝ)^2) = P/a^2 := by
      dsimp [a]
      field_simp [hk.ne',hP.ne',hnm.ne']
    rw [H] at h2
    simpa [div_eq_mul_inv,mul_comm] using h2
  have hBound : (1:ℝ)/2*(∫ r in Ioi 0, M r) ≤ C*Real.sqrt D/P+C*(D*Real.sqrt D) := by
    rw [hMval]
    have h := mul_le_mul_of_nonneg_left (add_le_add hpa (le_refl ((2/k)*(16*D/k))))
      (show 0≤(1:ℝ)/2*(C₁*Real.sqrt D) by positivity)
    have he : (1:ℝ)/2*(C₁*Real.sqrt D)*(4/(k^2*P)+(2/k)*(16*D/k)) =
        (2*C₁/k^2)*Real.sqrt D/P+C*(D*Real.sqrt D) := by dsimp [C]; ring
    rw [he] at h
    have hh : 2*C₁/k^2≤C := by dsimp [C]; gcongr; norm_num
    calc
      _ ≤ (2*C₁/k^2)*Real.sqrt D/P+C*(D*Real.sqrt D) := by simpa only [mul_assoc] using h
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg D)) hP.le) (le_refl (C*(D*Real.sqrt D)))
  rw [hAction,abs_mul,show |(1:ℝ)/2|=1/2 by norm_num]
  exact (mul_le_mul_of_nonneg_left hI (by norm_num)).trans hBound

/-- Exact local coercivity for source near-maximizers. The small-entropy
guard follows from off-diagonal vanishing on the shrinking free-law
localization ball; this statement does not assume a particular sup is attained. -/
theorem physical_nearmaximizer_entropy {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν]
    (hfin : klDiv ν (μ β Γ) ≠ ⊤) (hsmall : (klDiv ν (μ β Γ)).toReal≤1)
    (p : ℕ) (hp : 2≤p) {K ε : ℝ} (hK : 0≤K) (he : ε≤K/(p:ℝ)^2)
    (hnear : lawAction β p (μ β Γ) ≤
      lawAction β p ν-(klDiv ν (μ β Γ)).toReal+ε)
    (hAbsorb : (16*variationConstant β Γ/(kzero β Γ)^2) *
      Real.sqrt (klDiv ν (μ β Γ)).toReal≤1/4) :
    (klDiv ν (μ β Γ)).toReal ≤ 2*((16*variationConstant β Γ/(kzero β Γ)^2)^2+K)/(p:ℝ)^2 := by
  have h₁ := (le_abs_self (lawAction β p ν-lawAction β p (μ β Γ))).trans
    (physical_action_first_bound hβ hΓ ν hfin hsmall p hp)
  have hp' : 0<(p:ℝ) := by exact_mod_cast (by omega : 0<p)
  have hc' : 0≤16*variationConstant β Γ/(kzero β Γ)^2 :=
    div_nonneg (mul_nonneg (by norm_num) (variationConstant_pos β Γ).le) (sq_nonneg _)
  apply QuantumLocal.near_maximizer_entropy ENNReal.toReal_nonneg hc' hK hp' he hAbsorb
  linarith only [h₁,hnear]

end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.physical_action_first_bound
#print axioms FiniteOrderHelper.QuantumScore.physical_nearmaximizer_entropy
