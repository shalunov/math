module
public import MetricDecoding
public import CompactQuantizer
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Pairing
public import PrintedThresholdStability
public import FiniteSimplex
public import OptimalDomination
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all PrintedThresholdStability
import all MetricDecoding
public section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section FairBinaryVariance
variable {X : Type*} [MeasurableSpace X]
variable (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]
local notation "m" => a+b

def fairBinaryPosterior (x : X) : ℝ := clippedUnitDensity (a+b) a x

omit [IsFiniteMeasure a] [IsFiniteMeasure b] in
theorem fairBinaryPosterior_bounds (x : X) : fairBinaryPosterior a b x∈Icc (0:ℝ) 1 :=
  clippedUnitDensity_bounds _ _ _

omit [IsFiniteMeasure a] [IsFiniteMeasure b] in
theorem fairBinaryPosterior_measurable : Measurable (fairBinaryPosterior a b) :=
  clippedUnitDensity_measurable _ _

theorem fairBinaryPosterior_density_left :
    (m).withDensity (fun x=>ENNReal.ofReal (fairBinaryPosterior a b x))=a :=
  clippedUnitDensity_rep _ _ (Measure.le_add_right le_rfl)

theorem fairBinaryPosterior_density_right :
    (m).withDensity (fun x=>ENNReal.ofReal (1-fairBinaryPosterior a b x))=b := by
  let p := fairBinaryPosterior a b
  let f := fun x=>ENNReal.ofReal (p x)
  let g := fun x=>ENNReal.ofReal (1-p x)
  have hf : Measurable f := (fairBinaryPosterior_measurable a b).ennreal_ofReal
  have hfg : f+g=1 := by
    funext x
    have hB := fairBinaryPosterior_bounds a b x
    change ENNReal.ofReal (p x)+ENNReal.ofReal (1-p x)=1
    rw [← ENNReal.ofReal_add hB.1 (sub_nonneg.mpr hB.2),add_sub_cancel,ENNReal.ofReal_one]
  have h := withDensity_add_left hf (g := g) (μ := m)
  rw [hfg,withDensity_one,fairBinaryPosterior_density_left a b] at h
  have h1 : b+a=(m).withDensity g+a :=
    (add_comm b a).trans (h.trans (add_comm _ _))
  have h' := congrArg (fun η : Measure X=>η-a) h1
  simpa only [Measure.add_sub_cancel] using h'.symm

theorem fairBinaryPosterior_integral :
    (∫ x,fairBinaryPosterior a b x ∂m)=(a univ).toReal := by
  have h := threshold_real_weight_mass m (fairBinaryPosterior_measurable a b)
    (fairBinaryPosterior_bounds a b)
  rw [fairBinaryPosterior_density_left a b] at h
  exact h.symm

def fairBinaryRawRisk (f : X→ℝ) : ℝ :=
  ((∫ x,(1-f x)^2 ∂a)+(∫ x,(f x)^2 ∂b))/2

def fairBinaryRisk : ℝ :=
  (∫ x,fairBinaryPosterior a b x*(1-fairBinaryPosterior a b x) ∂m)/2

theorem fairBinaryRawRisk_decompose (f : X→ℝ) (hf : Measurable f)
    (hF : ∀ x,f x∈Icc (0:ℝ) 1) :
    fairBinaryRawRisk a b f =
      fairBinaryRisk a b+(∫ x,(f x-fairBinaryPosterior a b x)^2 ∂m)/2 := by
  let p := fairBinaryPosterior a b
  have hp := fairBinaryPosterior_measurable a b
  have hP x := fairBinaryPosterior_bounds a b x
  have hr (x : X) : 1-p x∈Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (hP x).2,sub_le_self _ (hP x).1⟩
  unfold fairBinaryRawRisk fairBinaryRisk
  have hL : (∫ x,(1-f x)^2 ∂a)=∫ x,p x*(1-f x)^2 ∂m := by
    calc
      _ = ∫ x,(1-f x)^2 ∂((m).withDensity (fun x=>ENNReal.ofReal (p x))) :=
        congrArg (fun ν : Measure X=>∫ x,(1-f x)^2 ∂ν) (fairBinaryPosterior_density_left a b).symm
      _ = _ := by
        have h := integral_withDensity_eq_integral_toReal_smul (μ:=m)
          (f:=fun x=>ENNReal.ofReal (p x)) hp.ennreal_ofReal
          (ae_of_all _ fun _=>ENNReal.ofReal_lt_top) (fun x=>(1-f x)^2)
        apply h.trans (integral_congr_ae (ae_of_all _ fun x=>?_))
        change (ENNReal.ofReal (p x)).toReal * (1-f x)^2=p x*(1-f x)^2
        rw [ENNReal.toReal_ofReal (hP x).1]
  have hR : (∫ x,(f x)^2 ∂b)=∫ x,(1-p x)*(f x)^2 ∂m := by
    calc
      _ = ∫ x,(f x)^2 ∂((m).withDensity (fun x=>ENNReal.ofReal (1-p x))) :=
        congrArg (fun ν : Measure X=>∫ x,(f x)^2 ∂ν) (fairBinaryPosterior_density_right a b).symm
      _ = _ := by
        have h := integral_withDensity_eq_integral_toReal_smul (μ:=m)
          (f:=fun x=>ENNReal.ofReal (1-p x))
          (measurable_const.sub hp).ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top) (fun x=>f x^2)
        apply h.trans (integral_congr_ae (ae_of_all _ fun x=>?_))
        change (ENNReal.ofReal (1-p x)).toReal * (f x)^2=(1-p x)*(f x)^2
        rw [ENNReal.toReal_ofReal (hr x).1]
  have hFL (x : X) : 1-f x∈Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hF x).2,sub_le_self _ (hF x).1⟩
  have sq_bounds (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : t^2∈Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]⟩
  have mul_bounds (s t : ℝ) (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
      s*t∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hs.1 ht.1,by simpa using mul_le_mul hs.2 ht.2 ht.1 zero_le_one⟩
  have hI₁ : Integrable (fun x=>p x*(1-f x)^2) m :=
    threshold_real_bounded_integrable _ (hp.mul ((measurable_const.sub hf).pow_const 2))
      (fun x=>mul_bounds _ _ (hP x) (sq_bounds _ (hFL x)))
  have hI₂ : Integrable (fun x=>(1-p x)*(f x)^2) m :=
    threshold_real_bounded_integrable _ ((measurable_const.sub hp).mul (hf.pow_const 2))
      (fun x=>mul_bounds _ _ (hr x) (sq_bounds _ (hF x)))
  have hI₃ : Integrable (fun x=>p x*(1-p x)) m :=
    threshold_real_bounded_integrable _ (hp.mul (measurable_const.sub hp))
      (fun x=>mul_bounds _ _ (hP x) (hr x))
  have hI₄ : Integrable (fun x=>(f x-p x)^2) m := threshold_real_bounded_integrable _
    ((hf.sub hp).pow_const 2) (fun x=>⟨sq_nonneg _,by
      have h := mul_nonneg (show 0≤1+(f x-p x) by linarith [(hF x).1,(hP x).2])
        (show 0≤1-(f x-p x) by linarith [(hF x).2,(hP x).1])
      nlinarith⟩)
  rw [hL,hR,← integral_add hI₁ hI₂]
  change _/2=(∫ x,p x*(1-p x) ∂m)/2+(∫ x,(f x-p x)^2 ∂m)/2
  rw [← add_div,← integral_add hI₃ hI₄]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun _=>by ring)

theorem fairBinaryRisk_achieved :
    IsLeast {r : ℝ | ∃ f : X→ℝ, Measurable f ∧ (∀ x,f x∈Icc (0:ℝ) 1) ∧
      fairBinaryRawRisk a b f=r} (fairBinaryRisk a b) := by
  refine ⟨⟨fairBinaryPosterior a b,fairBinaryPosterior_measurable a b,
      fairBinaryPosterior_bounds a b,?_⟩,?_⟩
  · rw [fairBinaryRawRisk_decompose a b _ (fairBinaryPosterior_measurable a b)
      (fairBinaryPosterior_bounds a b)]
    simp
  · rintro s ⟨f,hf,hF,rfl⟩
    rw [fairBinaryRawRisk_decompose a b f hf hF]
    exact le_add_of_nonneg_right (div_nonneg (integral_nonneg fun _=>sq_nonneg _) (by norm_num))

theorem fairBinaryVariance_from_constant (q : ℝ) (hq : q∈Icc (0:ℝ) 1)
    (hMean : (a univ).toReal=q*(m univ).toReal) :
    q*(1-q)*(m univ).toReal/2-fairBinaryRisk a b=
      (∫ x,(fairBinaryPosterior a b x-q)^2 ∂m)/2 := by
  have he : fairBinaryRawRisk a b (fun _=>q)=q*(1-q)*(m univ).toReal/2 := by
    unfold fairBinaryRawRisk
    simp only [integral_const,measureReal_def,smul_eq_mul]
    have hm : (m univ).toReal=(a univ).toReal+(b univ).toReal := by
      rw [Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rw [hm] at hMean ⊢
    nlinarith [congrArg (fun z=>q*z) hMean]
  have h := fairBinaryRawRisk_decompose a b (fun _=>q) measurable_const (fun _=>hq)
  rw [he] at h
  have hs : (∫ x,(fairBinaryPosterior a b x-q)^2 ∂m)=
      ∫ x,(q-fairBinaryPosterior a b x)^2 ∂m :=
    integral_congr_ae (ae_of_all _ fun _=>by ring)
  rw [hs]
  linarith

#print axioms fairBinaryRisk_achieved
#print axioms fairBinaryVariance_from_constant
end FairBinaryVariance
section FairBinaryCauchy
variable {X : Type*} [MeasurableSpace X]

theorem squared_integral_abs_le_mass (ν : Measure X) [IsFiniteMeasure ν]
    {f : X→ℝ} (h₁ : Integrable f ν) (h₂ : Integrable (fun x=>f x^2) ν) :
    (∫ x,|f x| ∂ν)^2≤(ν univ).toReal*(∫ x,f x^2 ∂ν) := by
  let M := (ν univ).toReal
  let L := ∫ x,|f x| ∂ν
  let R := ∫ x,f x^2 ∂ν
  have hM : 0≤M := ENNReal.toReal_nonneg
  change L^2≤M*R
  by_cases e : M=0
  · have hzero : ν univ=0 := ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) ENNReal.zero_ne_top).mp e)
    have hEq : L=0 := by
      unfold L
      rw [Measure.measure_univ_eq_zero.mp hzero,integral_zero_measure]
    rw [hEq,e]
    norm_num
  · have hp : 0<M := lt_of_le_of_ne hM (ne_comm.mp e)
    let t := L/M
    have he : ν.real univ=M := rfl
    have hAbs : Integrable (fun x=>|f x|) ν := h₁.abs
    have hi : Integrable (fun x=>2*t*|f x|) ν := hAbs.const_mul _
    have h := integral_nonneg (μ := ν) (f := fun x=>(|f x|-t)^2) (fun _=>sq_nonneg _)
    have hAlg (x : X) : (|f x|-t)^2=f x^2-2*t*|f x|+t^2 := by
      calc
        _=|f x|^2-2*t*|f x|+t^2 := by ring
        _=_ := by rw [sq_abs]
    simp_rw [hAlg] at h
    have hadd := integral_add (h₂.sub hi) (integrable_const (t^2) (μ:=ν))
    change (∫ x,f x^2-2*t*|f x|+t^2 ∂ν)=(∫ x,f x^2-2*t*|f x| ∂ν)+(∫ _ : X,t^2 ∂ν) at hadd
    have hsub := integral_sub h₂ hi
    change (∫ x,f x^2-2*t*|f x| ∂ν)=(∫ x,f x^2 ∂ν)-(∫ x,2*t*|f x| ∂ν) at hsub
    rw [hadd,hsub,integral_const_mul,integral_const,he,smul_eq_mul] at h
    change 0≤R-2*t*L+M*t^2 at h
    have ht : M*t=L := by rw [mul_comm]; exact div_mul_cancel₀ _ e
    have htl : M*t^2=L*t := by
      calc
        _=(M*t)*t := by ring
        _=_ := by rw [ht]
    rw [htl] at h
    have hle : L*t≤R := by linarith
    have hh := mul_le_mul_of_nonneg_left hle hM
    calc
      L^2=M*(L*t) := by rw [← ht]; ring
      _≤M*R := hh

theorem signed_of_bounded_density {ν μ : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {f : X→ℝ} (hMeas : Measurable f) (hF : ∀ x,f x∈Icc (0:ℝ) 1)
    (hμ : ν.withDensity (fun x=>ENNReal.ofReal (f x))=μ) :
    ν.withDensityᵥ f=μ.toSignedMeasure := by
  ext E hE
  rw [withDensityᵥ_apply (threshold_real_bounded_integrable ν hMeas hF) hE,
    Measure.toSignedMeasure_apply_measurable hE,measureReal_def,← hμ,withDensity_apply _ hE]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x=>(hF x).1))
    hMeas.aestronglyMeasurable

theorem fairBinaryVariance_scaled_two_laws (A B : Measure X) [IsFiniteMeasure A] [IsFiniteMeasure B]
    (s t : ℝ) (hs : s∈Icc (0:ℝ) 1)
    (hA : (A univ).toReal=s*t) (hB : (B univ).toReal=t) :
    (((A.toSignedMeasure-s • B.toSignedMeasure).totalVariation univ).toReal)^2 ≤
      2*(1+s)^3*t*
        ((s/(1+s))*(1-s/(1+s))*((A+B) univ).toReal/2-fairBinaryRisk A B) := by
  let ν := A+B
  let p := fairBinaryPosterior A B
  let q := s/(1+s)
  have hq : q∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs.1 (by linarith [hs.1]),(div_le_one (by linarith [hs.1] : 0<1+s)).mpr (by linarith)⟩
  have hν : (ν univ).toReal=(1+s)*t := by
    simp only [ν,Measure.add_apply,ENNReal.toReal_add (measure_ne_top A _) (measure_ne_top B _),hA,hB]
    ring
  have hP (x : X) := fairBinaryPosterior_bounds A B x
  have hmeas := fairBinaryPosterior_measurable A B
  have hComp (x : X) : 1-p x∈Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hP x).2,sub_le_self _ (hP x).1⟩
  have hPi : Integrable p ν := threshold_real_bounded_integrable _ hmeas hP
  have hCi : Integrable (fun x=>1-p x) ν := threshold_real_bounded_integrable _
    (measurable_const.sub hmeas) hComp
  have hA' : ν.withDensityᵥ p=A.toSignedMeasure :=
    signed_of_bounded_density hmeas hP (fairBinaryPosterior_density_left A B)
  have hB' : ν.withDensityᵥ (fun x=>1-p x)=B.toSignedMeasure :=
    signed_of_bounded_density (measurable_const.sub hmeas) hComp (fairBinaryPosterior_density_right A B)
  let f (x : X) := p x-s*(1-p x)
  have hf : Integrable f ν := hPi.sub (hCi.const_mul s)
  have hSigned : ν.withDensityᵥ f=A.toSignedMeasure-s • B.toSignedMeasure := by
    change ν.withDensityᵥ (p-s • (fun x=>1-p x))=_
    rw [withDensityᵥ_sub hPi (hCi.smul s),withDensityᵥ_smul,hA',hB']
  have hF (x : X) : f x∈Icc (-1:ℝ) 1 := by
    have ⟨h₀,h₁⟩ := hP x
    have hprod : 0≤s*(1-p x) := mul_nonneg hs.1 (sub_nonneg.mpr h₁)
    have hprod' : s*(1-p x)≤1 := by
      simpa using mul_le_mul hs.2 (hComp x).2 (hComp x).1 (by norm_num : 0≤(1:ℝ))
    change -1≤p x-s*(1-p x) ∧ p x-s*(1-p x)≤1
    exact ⟨by linarith,by linarith⟩
  have hSquare : Integrable (fun x=>f x^2) ν :=
    threshold_real_bounded_integrable _ ((hmeas.sub (measurable_const.mul (measurable_const.sub hmeas))).pow_const 2)
      (fun x=>by
        have hp₁ : 0≤1+f x := by linarith [(hF x).1]
        have hp₂ : 0≤1-f x := by linarith [(hF x).2]
        exact ⟨sq_nonneg _,by nlinarith [mul_nonneg hp₁ hp₂]⟩)
  rw [← hSigned,signedDensity_variation_univ hf,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _=>abs_nonneg _) hf.abs.aestronglyMeasurable]
  apply (squared_integral_abs_le_mass ν hf hSquare).trans_eq
  have hMean : (A univ).toReal=q*(ν univ).toReal := by
    rw [hA,hν]
    dsimp [q]
    field_simp [(show (1+s)≠0 by linarith [hs.1])]
  have hVar := fairBinaryVariance_from_constant A B q hq hMean
  change (ν univ).toReal*(∫ x,f x^2 ∂ν)=2*(1+s)^3*t*(q*(1-q)*(ν univ).toReal/2-fairBinaryRisk A B)
  rw [hVar,hν]
  have hEq (x : X) : f x^2=(1+s)^2*(p x-q)^2 := by
    unfold f q
    have hs' : (1+s)≠0 := by linarith [hs.1]
    field_simp
    ring
  simp_rw [hEq,integral_const_mul]
  ring

#print axioms squared_integral_abs_le_mass
#print axioms fairBinaryVariance_scaled_two_laws
end FairBinaryCauchy

section LocalVarianceReadout
variable {X : Type*} [MeasurableSpace X]

theorem local_squared_ratio_box {K L g : ℝ} (hK : 0≤K) (hL : 0≤L) (hg : 0≤g)
    (hBad : K*g<L^2) :
    ∃ b a : ℚ, 0<(b:ℝ) ∧ (b:ℝ)<L ∧ g<(a:ℝ) ∧ K*(a:ℝ)<(b:ℝ)^2 := by
  by_cases h : K=0
  · have hP : 0<L := by rw [h,zero_mul] at hBad; nlinarith
    obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hP
    obtain ⟨a,ha,_⟩ := exists_rat_btwn (show g<g+1 by linarith)
    exact ⟨b,a,hb,hb',ha,by rw [h,zero_mul]; positivity⟩
  · have hP : 0<K := lt_of_le_of_ne hK (ne_comm.mp h)
    let d := Real.sqrt (max 0 (K*g))
    have hd : 0≤d := Real.sqrt_nonneg _
    have hsq : d^2=max 0 (K*g) := Real.sq_sqrt (le_max_left _ _)
    have hpL : 0<L := by
      by_contra! hh
      have e : L=0 := le_antisymm hh hL
      subst L
      rw [zero_pow (by norm_num : 2≠0)] at hBad
      exact (not_lt_of_ge (mul_nonneg hK hg)) hBad
    have hdL : d<L := by
      have hk : max 0 (K*g)<L^2 := max_lt (by positivity) hBad
      nlinarith
    obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hdL
    have hgb : g<(b:ℝ)^2/K := (lt_div_iff₀ hP).mpr (by
      rw [mul_comm]
      exact (le_max_right _ _).trans_lt (by rw [← hsq]; nlinarith))
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hgb
    exact ⟨b,a,hd.trans_lt hb,hb',ha,by
      rw [mul_comm]
      exact (lt_div_iff₀ hP).mp ha'⟩

theorem threshold_squared_patch_bound_implies_ae (μ : Measure X) [IsFiniteMeasure μ]
    (K : ℝ) (hK : 0≤K) {L g : X→ℝ}
    (hL : Measurable L) (hg : Measurable g) (hi : Integrable L μ) (hj : Integrable g μ)
    (hLp : ∀ x,0≤L x) (hgp : ∀ x,0≤g x)
    (h : ∀ W,MeasurableSet W →
      (∫ x in W,L x ∂μ)^2≤K*(μ W).toReal*(∫ x in W,g x ∂μ)) :
    ∀ᵐ x ∂μ,(L x)^2≤K*g x := by
  classical
  let W (ba : ℚ×ℚ) := {x | (ba.1:ℝ)≤L x ∧ g x≤(ba.2:ℝ)}
  have hW (ba : ℚ×ℚ) : MeasurableSet (W ba) :=
    (measurableSet_le measurable_const hL).inter (measurableSet_le hg measurable_const)
  have hz (ba : ℚ×ℚ) (hb : 0<(ba.1:ℝ)) (hBad : K*(ba.2:ℝ)<(ba.1:ℝ)^2) :
      μ (W ba)=0 := by
    by_contra hn
    let V := W ba
    let v := (μ V).toReal
    have hv : 0<v := ENNReal.toReal_pos (by exact hn) (measure_ne_top _ _)
    have hl : (ba.1:ℝ)*v≤∫ x in V,L x ∂μ := by
      have h' := integral_mono_ae (μ:=μ.restrict V) (integrable_const (ba.1:ℝ)) hi.integrableOn
        ((ae_restrict_mem (hW ba)).mono fun x hx=>(show (ba.1:ℝ)≤L x from hx.1))
      rw [integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_comm] at h'
      exact h'
    have hr : (∫ x in V,g x ∂μ)≤(ba.2:ℝ)*v := by
      have h' := integral_mono_ae (μ:=μ.restrict V) hj.integrableOn (integrable_const (ba.2:ℝ))
        ((ae_restrict_mem (hW ba)).mono fun x hx=>(show g x≤(ba.2:ℝ) from hx.2))
      rw [integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_comm (v)] at h'
      exact h'
    have hsl : ((ba.1:ℝ)*v)^2≤(∫ x in V,L x ∂μ)^2 := by
      exact pow_le_pow_left₀ (mul_nonneg hb.le hv.le) hl _
    have hsr := mul_le_mul_of_nonneg_left hr (mul_nonneg hK hv.le)
    have hb' : ((ba.1:ℝ)*v)^2≤K*v*((ba.2:ℝ)*v) := hsl.trans ((h V (hW ba)).trans hsr)
    have hlt := mul_lt_mul_of_pos_right hBad (sq_pos_of_pos hv)
    nlinarith
  have hRead (ba : ℚ×ℚ) :
      ∀ᵐ x ∂μ,(0<(ba.1:ℝ)∧K*(ba.2:ℝ)<(ba.1:ℝ)^2)→x∉W ba := by
    by_cases hh : 0<(ba.1:ℝ)∧ K*(ba.2:ℝ)<(ba.1:ℝ)^2
    · exact (ae_iff.mpr (by simpa using hz ba hh.1 hh.2)).mono fun _ hx _=>hx
    · exact ae_of_all _ fun _ hx=>False.elim (hh hx)
  filter_upwards [ae_all_iff.mpr hRead] with x hx
  by_contra! h'
  obtain ⟨b,a,hb,hbL,ha,hBad⟩ := local_squared_ratio_box hK (hLp x) (hgp x) h'
  exact hx (b,a) ⟨hb,hBad⟩ ⟨hbL.le,ha.le⟩

#print axioms threshold_squared_patch_bound_implies_ae
end LocalVarianceReadout

section FairBinaryCarrier
variable {X : Type*} [MeasurableSpace X]
variable (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]
variable {C : Set X}

theorem fairBinaryPosterior_restrict (hC : MeasurableSet C) :
    fairBinaryPosterior (a.restrict C) (b.restrict C) =ᵐ[(a+b).restrict C] fairBinaryPosterior a b := by
  have h : a.restrict C=((a+b).restrict C).withDensity (a.rnDeriv (a+b)) := by
    rw [← restrict_withDensity hC,Measure.withDensity_rnDeriv_eq _ _
      (Measure.le_add_right (le_rfl : a≤a)).absolutelyContinuous]
  have hf := Measure.rnDeriv_withDensity ((a+b).restrict C) (Measure.measurable_rnDeriv a (a+b))
  rw [← h] at hf
  rw [Measure.restrict_add] at hf ⊢
  exact hf.mono fun x hx => congrArg (fun v : ℝ≥0∞ => (min v 1).toReal) hx

theorem fairBinaryRisk_restrict (hC : MeasurableSet C) :
    fairBinaryRisk (a.restrict C) (b.restrict C) =
      (∫ x in C,fairBinaryPosterior a b x*(1-fairBinaryPosterior a b x) ∂(a+b))/2 := by
  unfold fairBinaryRisk
  congr 1
  have hf := fairBinaryPosterior_restrict a b hC
  rw [Measure.restrict_add] at hf ⊢
  exact integral_congr_ae (hf.mono fun _ hx=>congrArg (fun u : ℝ=>u*(1-u)) hx)

/-- Both actual restricted pairs use the *same* physical carrier.
This is precisely what is needed for a fixed finite probe, not
a global point representation of all recovered host bands. -/
theorem fairBinaryRisk_partition (hC : MeasurableSet C) :
    fairBinaryRisk a b = fairBinaryRisk (a.restrict C) (b.restrict C) +
      fairBinaryRisk (a.restrict Cᶜ) (b.restrict Cᶜ) := by
  have hI : Integrable (fun x=> fairBinaryPosterior a b x*(1-fairBinaryPosterior a b x)) (a+b) :=
    threshold_real_bounded_integrable (a+b)
    ((fairBinaryPosterior_measurable a b).mul (measurable_const.sub (fairBinaryPosterior_measurable a b)))
    (fun x=>by
      have hx:=fairBinaryPosterior_bounds a b x
      exact ⟨mul_nonneg hx.1 (sub_nonneg.mpr hx.2),
        (mul_le_of_le_one_right hx.1 (sub_le_self 1 hx.1)).trans hx.2⟩)
  rw [fairBinaryRisk_restrict _ _ hC,fairBinaryRisk_restrict _ _ hC.compl,
    ←add_div,integral_add_compl hC hI]
  rfl

theorem fairBinaryRisk_zero_singular (h : a ⟂ₘ b) : fairBinaryRisk a b=0 := by
  obtain ⟨C,hC,hA,hB⟩ := h
  have hf : Measurable (Cᶜ.indicator (fun _=> (1:ℝ))) :=
    measurable_const.indicator hC.compl
  have hF (x : X) : Cᶜ.indicator (fun _=> (1:ℝ)) x∈Icc (0:ℝ) 1 := by
    by_cases hx : x∈Cᶜ <;> simp [Set.indicator_apply,hx]
  have hMin := (fairBinaryRisk_achieved a b).2
  have hRaw : fairBinaryRawRisk a b (Cᶜ.indicator (fun _=> (1:ℝ)))=0 := by
    unfold fairBinaryRawRisk
    have hFitA : (fun x=> (1-Cᶜ.indicator (fun _=> (1:ℝ)) x)^2) =ᵐ[a] (fun _=>0) := by
      have ha : ∀ᵐ x ∂a,x∈Cᶜ := by
        rw [ae_iff]
        change a Cᶜᶜ=0
        simpa only [compl_compl] using hA
      filter_upwards [ha] with x hx
      simp [Set.indicator_of_mem hx]
    have hFitB : (fun x=> (Cᶜ.indicator (fun _=> (1:ℝ)) x)^2) =ᵐ[b] (fun _=>0) := by
      have hb : ∀ᵐ x ∂b,x∈C := by rwa [ae_iff]
      filter_upwards [hb] with x hx
      simp [Set.indicator_apply,hx]
    rw [integral_congr_ae hFitA,integral_congr_ae hFitB]
    simp
  have hN : 0≤fairBinaryRisk a b := by
    unfold fairBinaryRisk
    exact div_nonneg (integral_nonneg fun x=>mul_nonneg (fairBinaryPosterior_bounds a b x).1
      (sub_nonneg.mpr (fairBinaryPosterior_bounds a b x).2)) (by norm_num)
  exact le_antisymm (hRaw ▸ hMin ⟨_,hf,hF,rfl⟩) hN

/-- The square-score comparison ignores a component where one law vanishes. -/
theorem fairBinaryRisk_add_singular_spare (d : Measure X) [IsFiniteMeasure d]
    (h : (a+b) ⟂ₘ d) :
    fairBinaryRisk (a+d) b=fairBinaryRisk a b := by
  obtain ⟨C,hC,hAB,hD⟩ := h
  have ha : a C=0 := nonpos_iff_eq_zero.mp ((Measure.le_add_right (le_rfl : a≤a) C).trans_eq hAB)
  have hb : b C=0 := nonpos_iff_eq_zero.mp ((Measure.le_add_left (le_rfl : b≤b) C).trans_eq hAB)
  have hA₀ : a.restrict C=0 := Measure.restrict_eq_zero.mpr ha
  have hB₀ : b.restrict C=0 := Measure.restrict_eq_zero.mpr hb
  have hD₀ : d.restrict Cᶜ=0 := Measure.restrict_eq_zero.mpr hD
  have hA₁ : a.restrict Cᶜ=a := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; change a Cᶜᶜ=0; simpa only [compl_compl] using ha)
  have hB₁ : b.restrict Cᶜ=b := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; change b Cᶜᶜ=0; simpa only [compl_compl] using hb)
  have he := fairBinaryRisk_partition (a+d) b hC
  rw [Measure.restrict_add,Measure.restrict_add,hB₀,hA₀,hA₁,hB₁,hD₀,zero_add,add_zero] at he
  rw [he,fairBinaryRisk_zero_singular _ _ Measure.MutuallySingular.zero_right,zero_add]

#print axioms fairBinaryRisk_partition
#print axioms fairBinaryRisk_add_singular_spare
end FairBinaryCarrier

section FairBinaryProportionalSublaws
variable {X : Type*} [MeasurableSpace X]
variable (b : Measure X) [IsFiniteMeasure b]

theorem fairBinaryRisk_proportional (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    let a := ENNReal.ofReal s • b
    fairBinaryRisk a b = (s/(1+s))*(1-s/(1+s))*((a+b) univ).toReal/2 := by
  let a := ENNReal.ofReal s • b
  letI : IsFiniteMeasure a := b.smul_finite ENNReal.ofReal_ne_top
  let r := s/(1+s)
  have hDen : 0<1+s := by linarith [hs.1]
  have hr : r∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs.1 hDen.le,(div_le_one hDen).mpr (by linarith)⟩
  have hD : (a+b).withDensity (fun _=>ENNReal.ofReal r)=a := by
    rw [withDensity_const]
    change ENNReal.ofReal r • (ENNReal.ofReal s • b + b) = ENNReal.ofReal s • b
    rw [show ENNReal.ofReal s • b + b = (ENNReal.ofReal s+1) • b by simp [add_smul],
      smul_smul,←ENNReal.ofReal_one,←ENNReal.ofReal_add hs.1 zero_le_one,
      ←ENNReal.ofReal_mul hr.1,add_comm s 1]
    congr 2
    exact div_mul_cancel₀ _ hDen.ne'
  have hq : fairBinaryPosterior a b =ᵐ[a+b] (fun _=>r) := by
    have h := Measure.rnDeriv_withDensity (a+b) (f:=fun _=>ENNReal.ofReal r) measurable_const
    rw [hD] at h
    filter_upwards [h] with x hx
    change (min (a.rnDeriv (a+b) x) 1).toReal=r
    rw [hx,min_eq_left (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.2),
      ENNReal.toReal_ofReal hr.1]
  change fairBinaryRisk a b=r*(1-r)*((a+b) univ).toReal/2
  unfold fairBinaryRisk
  rw [integral_congr_ae (hq.mono (fun _ hx=>congrArg (fun t : ℝ=>t*(1-t)) hx)),
    integral_const,smul_eq_mul,measureReal_def,mul_comm]

theorem fairBinaryRisk_proportional_of_mass_match
    {Ω : Type*} [MeasurableSpace Ω] (A B : Measure Ω) [IsFiniteMeasure A] [IsFiniteMeasure B]
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
    (hA : A univ=ENNReal.ofReal s*b univ) (hB : B univ=b univ) :
    let a := ENNReal.ofReal s • b
    fairBinaryRisk a b = (s/(1+s))*(1-s/(1+s))*((A+B) univ).toReal/2 := by
  let a := ENNReal.ofReal s • b
  have hm : (a+b) univ=(A+B) univ := by
    simp only [a,Measure.add_apply,Measure.smul_apply,smul_eq_mul,hA,hB]
  simpa only [a,hm] using fairBinaryRisk_proportional b s hs

omit [IsFiniteMeasure b] in
theorem fairBinaryRisk_proper_label_scaling
    [IsFiniteMeasure b] (d : Measure X) [IsFiniteMeasure d]
    {Ω : Type*} [MeasurableSpace Ω] (A B e : Measure Ω)
    [IsFiniteMeasure A] [IsFiniteMeasure B] [IsFiniteMeasure e]
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
    (hA : A univ=ENNReal.ofReal s*b univ) (hB : B univ=b univ)
    (hSource : (ENNReal.ofReal s • b+b) ⟂ₘ d) (hHost : (A+B) ⟂ₘ e) :
    (((A.toSignedMeasure-s • B.toSignedMeasure).totalVariation univ).toReal)^2 ≤
      2*(1+s)^3*(b univ).toReal*
        (fairBinaryRisk (ENNReal.ofReal s • b+d) b-fairBinaryRisk (A+e) B) := by
  letI : IsFiniteMeasure (ENNReal.ofReal s • b) := b.smul_finite ENNReal.ofReal_ne_top
  rw [fairBinaryRisk_add_singular_spare _ _ _ hSource,
    fairBinaryRisk_add_singular_spare _ _ _ hHost,
    fairBinaryRisk_proportional_of_mass_match b A B s hs hA hB]
  exact fairBinaryVariance_scaled_two_laws A B s (b univ).toReal hs
    (by rw [hA,ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.1]) (by rw [hB])

#print axioms fairBinaryRisk_proper_label_scaling
end FairBinaryProportionalSublaws

section IntrinsicCuts
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
universe us uo ub uy
variable {X : Type us} {B : Type ub} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : X → B} {q : Ω → B} {m : Measure B} [IsFiniteMeasure m]

lemma solidHull_zero :
    InMeasureSolidHull P p m 0 := by
  refine ⟨CountablyGeneratedAC.zero P,?_⟩
  rw [Measure.map_zero]
  exact bot_le

private lemma nonlinear_disjoint_add_of_lattice {E : Measure X → Measure Ω}
    (hFinite : ∀ ν, InMeasureSolidHull P p m ν → IsFiniteMeasure (E ν))
    (hZero : E 0=0)
    (hInf : ∀ u v, InMeasureSolidHull P p m u → InMeasureSolidHull P p m v →
      E (u⊓v)=E u⊓E v)
    (hSup : ∀ u v, InMeasureSolidHull P p m u → InMeasureSolidHull P p m v →
      InMeasureSolidHull P p m (u⊔v) → E (u⊔v)=E u⊔E v)
    (hp : Measurable p) {u v : Measure X}
    (h : InMeasureSolidHull P p m (u+v)) (hSing : u ⟂ₘ v) :
    E (u+v)=E u+E v := by
  have hu := h.downward hp (Measure.le_add_right (le_rfl : u≤u))
  have hv := h.downward hp (Measure.le_add_left (le_rfl : v≤v))
  have huv : u⊓v=0 := (Measure.mutuallySingular_iff_disjoint.mp hSing).eq_bot
  letI : IsFiniteMeasure u := measure_solidHull_finite hp hu.2
  letI : IsFiniteMeasure v := measure_solidHull_finite hp hv.2
  letI : IsFiniteMeasure (E u) := hFinite u hu
  letI : IsFiniteMeasure (E v) := hFinite v hv
  have hSupEq : u⊔v=u+v := by
    simpa only [huv,add_zero] using finite_measure_join_add_meet u v
  have hInfE : E u⊓E v=0 := by rw [←hInf u v hu hv,huv,hZero]
  rw [← hSupEq,hSup u v hu hv (hSupEq ▸ h)]
  simpa only [hInfE,add_zero] using finite_measure_join_add_meet (E u) (E v)

theorem unmarked_nonlinear_disjoint_add (hp : Measurable p) {D SD E}
    (hE : NonlinearMeasureSolidExtensionSpec P p hp m T D SD E)
    {u v : Measure X} (h : InMeasureSolidHull P p m (u+v)) (hSing : u ⟂ₘ v) :
    E (u+v)=E u+E v :=
  nonlinear_disjoint_add_of_lattice (P:=P) (p:=p) (m:=m) hE.finite
    (Measure.measure_univ_eq_zero.mp (by simpa only [Measure.coe_zero,Pi.zero_apply] using hE.mass 0 (solidHull_zero)))
    hE.inf hE.sup hp h hSing

theorem marked_nonlinear_disjoint_add (hp : Measurable p) (hq : Measurable q) {D E}
    (hE : MarkedGlobalNonlinearSpec P T p q m D E)
    {u v : Measure X} (h : InMeasureSolidHull P p m (u+v)) (hSing : u ⟂ₘ v) :
    E (u+v)=E u+E v := by
  apply nonlinear_disjoint_add_of_lattice (P:=P) (p:=p) (m:=m) hE.finite _ hE.inf (fun u v _ _ hv=>hE.sup u v hv) hp h hSing
  have hMap := congrArg (fun a : Measure B=>a univ) (hE.base 0 (solidHull_zero))
  exact Measure.measure_univ_eq_zero.mp (by
    simpa only [Measure.map_apply hq MeasurableSet.univ,preimage_univ,Measure.map_zero,Measure.coe_zero,Pi.zero_apply] using hMap)

theorem marked_nonlinear_base_cut (hp : Measurable p) (hq : Measurable q) {D E}
    (hE : MarkedGlobalNonlinearSpec P T p q m D E)
    {ν : Measure X} (hν : InMeasureSolidHull P p m ν) {C : Set B} (hC : MeasurableSet C) :
    E (ν.restrict (p ⁻¹' C)) = (E ν).restrict (q ⁻¹' C) := by
  have hr := hν.downward hp (Measure.restrict_le_self (s:=p ⁻¹' C))
  letI : IsFiniteMeasure (E ν) := hE.finite ν hν
  letI : IsFiniteMeasure (E (ν.restrict (p ⁻¹' C))) := hE.finite _ hr
  have hMap : (E (ν.restrict (p ⁻¹' C))).map q = ((E ν).restrict (q ⁻¹' C)).map q := by
    rw [hE.base _ hr,←Measure.restrict_map hp hC,←Measure.restrict_map hq hC,hE.base ν hν]
  have hNull : E (ν.restrict (p ⁻¹' C)) (q ⁻¹' C)ᶜ=0 := by
    have hh := congrArg (fun a : Measure B=>a Cᶜ) hMap
    simpa only [Measure.map_apply hq hC.compl,preimage_compl,
      Measure.restrict_apply (hq hC).compl,compl_inter_self,measure_empty] using hh
  have hSupport : (E (ν.restrict (p ⁻¹' C))).restrict (q ⁻¹' C)=E (ν.restrict (p ⁻¹' C)) :=
    Measure.restrict_eq_self_of_ae_mem (by rwa [ae_iff])
  have hle : E (ν.restrict (p ⁻¹' C))≤(E ν).restrict (q ⁻¹' C) := by
    nth_rw 1 [← hSupport]
    exact Measure.restrict_mono_measure (hE.mono hν Measure.restrict_le_self) _
  refine Measure.eq_of_le_of_measure_univ_eq hle ?_
  have hh := congrArg (fun a : Measure B=>a univ) hMap
  simpa only [Measure.map_apply hq MeasurableSet.univ,preimage_univ] using hh

/-- All test-relative original event cuts commute with the nonlinear extension.
The conclusion names an intrinsic band, and not one spatial cut valid for every law. -/
theorem unmarked_nonlinear_original_event_cut (hp : Measurable p)
    {D : PositiveBandArrow T P} {A : PartialRowRepresentation P T p} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp m T D.map D.toSignedLinear E)
    {ν : Measure X} (hν : InMeasureSolidHull P p m ν) {C : Set X} (hC : MeasurableSet C) :
    letI := hE.finite ν hν
    E (ν.restrict C) = finiteBandPart (partialRowBandImage A (sourceEventFamily P C)) (E ν) := by
  let G := partialRowBandImage A (sourceEventFamily P C)
  let r := ν.restrict C
  have hr := hν.downward hp (Measure.restrict_le_self (s:=C))
  letI : IsFiniteMeasure ν := measure_solidHull_finite hp hν.2
  letI : IsFiniteMeasure r := inferInstanceAs (IsFiniteMeasure (ν.restrict C))
  letI : IsFiniteMeasure (E r) := hE.finite r hr
  letI : IsFiniteMeasure (E ν) := hE.finite ν hν
  have hMono : E r≤E ν :=
    le_of_inf_eq (by rw [← hE.inf _ _ hr hν,inf_eq_left.mpr Measure.restrict_le_self])
  have hComm (u : Measure X) [IsFiniteMeasure u] (hu : InMeasureSolidHull P p m u)
      [IsFiniteMeasure (E u)] : D.map (finiteBandPart G (E u))=u.restrict C := by
    simpa only [hE.recover u hu,sourceEventFamily_projection hu.1 hC] using
      (hA.intertwine (sourceEventFamily P C) (E u) (hE.image u hu))
  have hh (u : Measure X) [IsFiniteMeasure u] (hu : InMeasureSolidHull P p m u)
      [IsFiniteMeasure (E u)] :
      finiteBandPart G (E u) univ=(u.restrict C) univ := by
    rw [←hD.imageMass _ (finiteBandPart_mem G (E u) |>.of_generators
        (fun j=>partialRowBandImage_mem A (sourceEventFamily P C) j)),hComm u hu]
  have hId : finiteBandPart G (E r)=E r := by
    refine Measure.eq_of_le_of_measure_univ_eq (finiteBandPart_le _ _) ?_
    rw [hh r hr,Measure.restrict_restrict hC,inter_self,hE.mass r hr]
  have hl : E r≤finiteBandPart G (E ν) :=
    finiteBandPart_greatest G (by rw [← hId]; exact finiteBandPart_mem G (E r)) hMono
  refine Measure.eq_of_le_of_measure_univ_eq hl ?_
  rw [hE.mass r hr,hh ν hν]

#print axioms unmarked_nonlinear_disjoint_add
#print axioms marked_nonlinear_disjoint_add
#print axioms marked_nonlinear_base_cut
#print axioms unmarked_nonlinear_original_event_cut
end IntrinsicCuts

section FairBinaryRiskReadout
universe us uo ub uy
variable {X : Type us} {B : Type ub} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : X → B} {m : Measure B} [IsFiniteMeasure m]
set_option linter.unusedSectionVars false

def fairBinaryLossDensity {S : Type*} [MeasurableSpace S] (a b : Measure S) (x : S) : ℝ :=
  fairBinaryPosterior a b x*(1-fairBinaryPosterior a b x)/2

def fairBinaryLossMeasure {S : Type*} [MeasurableSpace S] (a b : Measure S) : Measure S :=
  (a+b).withDensity (fun x=>ENNReal.ofReal (fairBinaryLossDensity a b x))

lemma fairBinaryLossDensity_measurable {S : Type*} [MeasurableSpace S] (a b : Measure S) :
    Measurable (fairBinaryLossDensity a b) :=
  ((fairBinaryPosterior_measurable a b).mul
    (measurable_const.sub (fairBinaryPosterior_measurable a b))).div_const _

lemma fairBinaryLossDensity_bounds {S : Type*} [MeasurableSpace S] (a b : Measure S) (x : S) :
    fairBinaryLossDensity a b x∈Icc (0:ℝ) 1 := by
  have hx := fairBinaryPosterior_bounds a b x
  have h : 0≤fairBinaryPosterior a b x*(1-fairBinaryPosterior a b x) :=
    mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hh : fairBinaryPosterior a b x*(1-fairBinaryPosterior a b x)≤1 :=
    (mul_le_of_le_one_right hx.1 (sub_le_self 1 hx.1)).trans hx.2
  refine ⟨div_nonneg h (by norm_num),?_⟩
  unfold fairBinaryLossDensity
  linarith

theorem fairBinaryLossMeasure_le {S : Type*} [MeasurableSpace S] (a b : Measure S) :
    fairBinaryLossMeasure a b≤a+b := by
  unfold fairBinaryLossMeasure
  nth_rw 2 [← withDensity_one (μ:=a+b)]
  exact withDensity_mono (ae_of_all _ fun x=>by
    simpa using ENNReal.ofReal_le_ofReal (fairBinaryLossDensity_bounds a b x).2)

instance fairBinaryLossMeasure_finite {S : Type*} [MeasurableSpace S] (a b : Measure S)
    [IsFiniteMeasure a] [IsFiniteMeasure b] : IsFiniteMeasure (fairBinaryLossMeasure a b) :=
  isFiniteMeasure_of_le (a+b) (fairBinaryLossMeasure_le a b)

theorem fairBinaryLossMeasure_mass {S : Type*} [MeasurableSpace S] (a b : Measure S)
    [IsFiniteMeasure a] [IsFiniteMeasure b] :
    (fairBinaryLossMeasure a b univ).toReal=fairBinaryRisk a b := by
  rw [show fairBinaryRisk a b=∫ x,fairBinaryLossDensity a b x ∂(a+b) by
    unfold fairBinaryRisk fairBinaryLossDensity
    rw [integral_div]]
  exact threshold_real_weight_mass _ (fairBinaryLossDensity_measurable a b)
    (fairBinaryLossDensity_bounds a b)

theorem fairBinaryLossMeasure_restrict {S : Type*} [MeasurableSpace S] (a b : Measure S)
    [IsFiniteMeasure a] [IsFiniteMeasure b] {C : Set S} (hC : MeasurableSet C) :
    (fairBinaryLossMeasure a b).restrict C = fairBinaryLossMeasure (a.restrict C) (b.restrict C) := by
  unfold fairBinaryLossMeasure
  rw [restrict_withDensity hC,← Measure.restrict_add]
  exact withDensity_congr_ae ((fairBinaryPosterior_restrict a b hC).symm.mono (fun x hx=>
    congrArg (fun t : ℝ=>ENNReal.ofReal (t*(1-t)/2)) hx))

/-- A *single countably additive loss measure* gives all patchwise fair risks.
In the unmarked case the test-relative host carrier is chosen only for
the one finite pair (and hence for its loss measure), never for all laws. -/
theorem unmarked_fairBinaryRisk_actualReadout (hp : Measurable p)
    {D : PositiveBandArrow T P} {A : PartialRowRepresentation P T p} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp m T D.map D.toSignedLinear E)
    {u v : Measure X} (hu : InMeasureSolidHull P p m u) (hv : InMeasureSolidHull P p m v)
    {C : Set X} (hC : MeasurableSet C) :
    letI := hE.finite u hu
    letI := hE.finite v hv
    (D.map (fairBinaryLossMeasure (E u) (E v)) C).toReal =
      fairBinaryRisk (E (u.restrict C)) (E (v.restrict C)) := by
  letI : IsFiniteMeasure (E u) := hE.finite u hu
  letI : IsFiniteMeasure (E v) := hE.finite v hv
  let a := E u
  let b := E v
  let L := fairBinaryLossMeasure a b
  let G := partialRowBandImage A (sourceEventFamily P C)
  let V := bandCarrier G (a+b)
  have hV : MeasurableSet V := bandCarrier_measurable _ _
  have hL : CountablyGeneratedAC T L :=
    ((hE.image u hu).add (hE.image v hv)).mono (fairBinaryLossMeasure_le a b)
  letI : IsFiniteMeasure (D.map L) := D.finite L hL
  have hComm : D.map (finiteBandPart G L) = (D.map L).restrict C := by
    have hh := hA.intertwine (sourceEventFamily P C) L hL
    simpa only [sourceEventFamily_projection (D.mem L hL) hC] using hh
  have hAC : CountablyGeneratedAC T (finiteBandPart G L) :=
    hL.mono (finiteBandPart_le G L)
  have hMass : D.map L C=finiteBandPart G L univ := by
    rw [← hD.imageMass _ hAC,hComm,Measure.restrict_apply_univ]
  have ha : E (u.restrict C)=a.restrict V := by
    rw [unmarked_nonlinear_original_event_cut hp hD hA hE hu hC]
    exact finiteBandPart_eq_restrict_of_le G (show a≤a+b from Measure.le_add_right le_rfl)
  have hb : E (v.restrict C)=b.restrict V := by
    rw [unmarked_nonlinear_original_event_cut hp hD hA hE hv hC]
    exact finiteBandPart_eq_restrict_of_le G (show b≤a+b from Measure.le_add_left le_rfl)
  rw [show D.map (fairBinaryLossMeasure (E u) (E v)) C=D.map L C from rfl,hMass,
    finiteBandPart_eq_restrict_of_le G (fairBinaryLossMeasure_le a b),fairBinaryLossMeasure_restrict a b hV,
    ha,hb,fairBinaryLossMeasure_mass]

theorem marked_fairBinaryRisk_actualReadout (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    {D E} (hE : MarkedGlobalNonlinearSpec P T p q m D E)
    {u v : Measure X} (hu : InMeasureSolidHull P p m u) (hv : InMeasureSolidHull P p m v)
    {C : Set B} (hC : MeasurableSet C) :
    ((fairBinaryLossMeasure (E u) (E v)).map q C).toReal =
      fairBinaryRisk (E (u.restrict (p ⁻¹' C))) (E (v.restrict (p ⁻¹' C))) := by
  letI : IsFiniteMeasure (E u) := hE.finite u hu
  letI : IsFiniteMeasure (E v) := hE.finite v hv
  rw [marked_nonlinear_base_cut hp hq hE hu hC,marked_nonlinear_base_cut hp hq hE hv hC,
    ←fairBinaryLossMeasure_mass,←fairBinaryLossMeasure_restrict _ _ (hq hC),
    Measure.restrict_apply_univ,Measure.map_apply hq hC]

#print axioms unmarked_fairBinaryRisk_actualReadout
#print axioms marked_fairBinaryRisk_actualReadout
end FairBinaryRiskReadout

section FairBinaryVariationReadout
universe us uo ub uy
variable {X : Type us} {B : Type ub} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y → Measure X} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : X → B} {m : Measure B} [IsFiniteMeasure m]

theorem signedTotalVariation_restrict_exact {S : Type*} [MeasurableSpace S]
    (s : SignedMeasure S) {C : Set S} (hC : MeasurableSet C) :
    SignedMeasure.totalVariation (s.restrict C)=s.totalVariation.restrict C := by
  let J := s.toJordanDecomposition
  let K : JordanDecomposition S :=
    ⟨J.posPart.restrict C,J.negPart.restrict C,
      J.mutuallySingular.mono Measure.restrict_le_self Measure.restrict_le_self⟩
  have he : s.restrict C=K.toSignedMeasure := by
    change s.restrict C=(J.posPart.restrict C).toSignedMeasure-(J.negPart.restrict C).toSignedMeasure
    rw [←Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hC,
      ←Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hC,←VectorMeasure.restrict_sub]
    exact congrArg (fun z : SignedMeasure S=>z.restrict C) (signed_eq_diff_parts s)
  rw [SignedMeasure.totalVariation,SignedMeasure.toJordanDecomposition_eq he]
  exact (Measure.restrict_add _ _ _).symm

theorem signedScaledDiff_restrict_exact {S : Type*} [MeasurableSpace S]
    (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b] {C : Set S}
    (hC : MeasurableSet C) (c : ℝ) :
    (a.toSignedMeasure-c • b.toSignedMeasure).restrict C=
      (a.restrict C).toSignedMeasure-c • (b.restrict C).toSignedMeasure := by
  rw [VectorMeasure.restrict_sub,VectorMeasure.restrict_smul,
    ←Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hC,
    ←Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hC]

theorem unmarked_fairBinaryVariation_actualReadout (hp : Measurable p)
    {D : PositiveBandArrow T P} {A : PartialRowRepresentation P T p} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp m T D.map D.toSignedLinear E)
    {u v : Measure X} (hu : InMeasureSolidHull P p m u) (hv : InMeasureSolidHull P p m v)
    {C : Set X} (hC : MeasurableSet C) (c : ℝ) :
    letI := hE.finite u hu
    letI := hE.finite v hv
    letI := hE.finite (u.restrict C) (hu.downward hp Measure.restrict_le_self)
    letI := hE.finite (v.restrict C) (hv.downward hp Measure.restrict_le_self)
    D.map ((E u).toSignedMeasure-c • (E v).toSignedMeasure).totalVariation C =
      ((E (u.restrict C)).toSignedMeasure-c • (E (v.restrict C)).toSignedMeasure).totalVariation univ := by
  letI : IsFiniteMeasure (E u) := hE.finite u hu
  letI : IsFiniteMeasure (E v) := hE.finite v hv
  letI : IsFiniteMeasure (E (u.restrict C)) := hE.finite _ (hu.downward hp Measure.restrict_le_self)
  letI : IsFiniteMeasure (E (v.restrict C)) := hE.finite _ (hv.downward hp Measure.restrict_le_self)
  let a := E u
  let b := E v
  let z := a.toSignedMeasure-c • b.toSignedMeasure
  have hza : CountablyGeneratedAC T z.totalVariation := by
    let sa : signedGeneratedBand T := ⟨a.toSignedMeasure,signed_toSignedMeasure_mem T a (hE.image u hu)⟩
    let sb : signedGeneratedBand T := ⟨b.toSignedMeasure,signed_toSignedMeasure_mem T b (hE.image v hv)⟩
    exact (sa-c • sb).2
  let L := z.totalVariation
  let G := partialRowBandImage A (sourceEventFamily P C)
  let M := a+b+L
  let V := bandCarrier G M
  have hV : MeasurableSet V := bandCarrier_measurable _ _
  letI : IsFiniteMeasure (D.map L) := D.finite _ hza
  have hComm : D.map (finiteBandPart G L) = (D.map L).restrict C := by
    have hh := hA.intertwine (sourceEventFamily P C) L hza
    simpa only [sourceEventFamily_projection (D.mem L hza) hC] using hh
  have hMass : D.map L C=finiteBandPart G L univ := by
    rw [←hD.imageMass _ (hza.mono (finiteBandPart_le G L)),hComm,Measure.restrict_apply_univ]
  have ha : E (u.restrict C)=a.restrict V := by
    rw [unmarked_nonlinear_original_event_cut hp hD hA hE hu hC]
    exact finiteBandPart_eq_restrict_of_le G (show a≤M from
      (Measure.le_add_right (le_rfl:a≤a)).trans (Measure.le_add_right le_rfl))
  have hb : E (v.restrict C)=b.restrict V := by
    rw [unmarked_nonlinear_original_event_cut hp hD hA hE hv hC]
    exact finiteBandPart_eq_restrict_of_le G (show b≤M from
      (Measure.le_add_left (le_rfl:b≤b)).trans (Measure.le_add_right le_rfl))
  have hEq (d e : Measure Ω) [IsFiniteMeasure d] [IsFiniteMeasure e] (hde : d=e) :
      d.toSignedMeasure=e.toSignedMeasure := finite_signed_conversion_congr hde
  change D.map L C=((E (u.restrict C)).toSignedMeasure-c • (E (v.restrict C)).toSignedMeasure).totalVariation univ
  rw [hMass,finiteBandPart_eq_restrict_of_le G (show L≤M from Measure.le_add_left le_rfl),
    ←signedTotalVariation_restrict_exact _ hV,signedScaledDiff_restrict_exact a b hV,
    hEq _ _ ha,hEq _ _ hb]

theorem marked_fairBinaryVariation_actualReadout (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    {D E} (hE : MarkedGlobalNonlinearSpec P T p q m D E)
    {u v : Measure X} (hu : InMeasureSolidHull P p m u) (hv : InMeasureSolidHull P p m v)
    {C : Set B} (hC : MeasurableSet C) (c : ℝ) :
    letI := hE.finite u hu
    letI := hE.finite v hv
    letI := hE.finite (u.restrict (p ⁻¹' C)) (hu.downward hp Measure.restrict_le_self)
    letI := hE.finite (v.restrict (p ⁻¹' C)) (hv.downward hp Measure.restrict_le_self)
    (((E u).toSignedMeasure-c • (E v).toSignedMeasure).totalVariation.map q) C =
      ((E (u.restrict (p ⁻¹' C))).toSignedMeasure-c •
        (E (v.restrict (p ⁻¹' C))).toSignedMeasure).totalVariation univ := by
  letI : IsFiniteMeasure (E u) := hE.finite u hu
  letI : IsFiniteMeasure (E v) := hE.finite v hv
  letI : IsFiniteMeasure (E (u.restrict (p ⁻¹' C))) := hE.finite _ (hu.downward hp Measure.restrict_le_self)
  letI : IsFiniteMeasure (E (v.restrict (p ⁻¹' C))) := hE.finite _ (hv.downward hp Measure.restrict_le_self)
  have hEq (d e : Measure Ω) [IsFiniteMeasure d] [IsFiniteMeasure e] (hde : d=e) :
      d.toSignedMeasure=e.toSignedMeasure := finite_signed_conversion_congr hde
  rw [Measure.map_apply hq hC,←Measure.restrict_apply_univ,←signedTotalVariation_restrict_exact _ (hq hC),
    signedScaledDiff_restrict_exact _ _ (hq hC),hEq _ _ (marked_nonlinear_base_cut hp hq hE hu hC),
    hEq _ _ (marked_nonlinear_base_cut hp hq hE hv hC)]

#print axioms unmarked_fairBinaryVariation_actualReadout
#print axioms marked_fairBinaryVariation_actualReadout
end FairBinaryVariationReadout

section FairBinaryIntegratedPrior
open scoped Interval
variable {S : Type*} [MeasurableSpace S]

/-- Reflection about the midpoint gives the integral of the identity
without a derivative, hence no calculus trust boundary. -/
theorem fairPriorIntegral_id (u : ℝ) :
    (∫ x in (0:ℝ)..u,x)=u^2/2 := by
  have h := intervalIntegral.integral_comp_sub_left (f:=fun t : ℝ=>t) (a:=0) (b:=u) u
  have h' : (∫ x in (0:ℝ)..u,u-x)=∫ x in (0:ℝ)..u,x := by
    simpa only [sub_self,sub_zero] using h
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ=>x) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_const] at h'
  simp only [sub_zero,smul_eq_mul] at h'
  linarith

theorem fairPriorIntegral_scalar (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..1,min (x*s) ((1-x)*(1-s)))=s*(1-s)/2 := by
  let u := 1-s
  have hu : 0≤u := sub_nonneg.mpr hs.2
  have hv : u≤1 := sub_le_self _ hs.1
  let f := fun x : ℝ=>min (x*s) ((1-x)*(1-s))
  have hf : Continuous f := by unfold f; fun_prop
  have hw₁ : (∫ x in (0:ℝ)..u,f x)=∫ x in (0:ℝ)..u,x*s := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hu] at hx
    show min (x*s) ((1-x)*(1-s))=_
    apply min_eq_left
    dsimp [u] at hx
    nlinarith [hx.2]
  have hw₂ : (∫ x in u..(1:ℝ),f x)=∫ x in u..(1:ℝ),(1-x)*(1-s) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hv] at hx
    show min (x*s) ((1-x)*(1-s))=_
    apply min_eq_right
    dsimp [u] at hx
    nlinarith [hx.1]
  have hTail : (∫ x in u..(1:ℝ),1-x)=s^2/2 := by
    have h := intervalIntegral.integral_comp_sub_left (f:=fun t : ℝ=>t) (a:=u) (b:=1) 1
    simpa only [u,sub_self,sub_sub_cancel,fairPriorIntegral_id] using h
  change (∫ x in (0:ℝ)..1,f x)=_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _),hw₁,hw₂,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,fairPriorIntegral_id,hTail]
  dsimp [u]
  ring

def fairPriorWeightedMeet (a b : Measure S) (s : ℝ) : ℝ :=
  (((ENNReal.ofReal s • a) ⊓ (ENNReal.ofReal (1-s) • b)) univ).toReal

theorem fairPriorWeightedMeet_integral (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (c : ℝ) (hc : c∈Icc (0:ℝ) 1) :
    fairPriorWeightedMeet a b c =
      ∫ x,min (c*fairBinaryPosterior a b x) ((1-c)*(1-fairBinaryPosterior a b x)) ∂(a+b) := by
  let p := fairBinaryPosterior a b
  let f := fun x=>c*p x
  let g := fun x=>(1-c)*(1-p x)
  have hP := fairBinaryPosterior_bounds a b
  have hp := fairBinaryPosterior_measurable a b
  have h₁ : Measurable f := measurable_const.mul hp
  have h₂ : Measurable g := measurable_const.mul (measurable_const.sub hp)
  have hb₁ (x : S) : f x∈Icc (0:ℝ) 1 := by
    refine ⟨mul_nonneg hc.1 (hP x).1,?_⟩
    exact (mul_le_of_le_one_right hc.1 (hP x).2).trans hc.2
  have hb₂ (x : S) : g x∈Icc (0:ℝ) 1 := by
    refine ⟨mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr (hP x).2),?_⟩
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hc.2) (sub_le_self 1 (hP x).1)).trans
      (sub_le_self 1 hc.1)
  have he₁ : (a+b).withDensity (fun x=>ENNReal.ofReal (f x))=ENNReal.ofReal c • a := by
    simp only [f,ENNReal.ofReal_mul hc.1]
    exact (withDensity_smul (ENNReal.ofReal c) hp.ennreal_ofReal).trans
      (congrArg (fun r : Measure S=>ENNReal.ofReal c • r) (fairBinaryPosterior_density_left a b))
  have he₂ : (a+b).withDensity (fun x=>ENNReal.ofReal (g x))=ENNReal.ofReal (1-c) • b := by
    simp only [g,ENNReal.ofReal_mul (sub_nonneg.mpr hc.2)]
    exact (withDensity_smul (ENNReal.ofReal (1-c)) (measurable_const.sub hp).ennreal_ofReal).trans
      (congrArg (fun r : Measure S=>ENNReal.ofReal (1-c) • r) (fairBinaryPosterior_density_right a b))
  letI : IsFiniteMeasure ((a+b).withDensity (fun x=>ENNReal.ofReal (f x))) :=
    isFiniteMeasure_withDensity_ofReal (threshold_real_bounded_integrable _ h₁ hb₁).2
  have hm : ((a+b).withDensity (fun x=>ENNReal.ofReal (f x))) ⊓
      ((a+b).withDensity (fun x=>ENNReal.ofReal (g x))) =
        (a+b).withDensity (fun x=>ENNReal.ofReal (min (f x) (g x))) := by
    rw [finite_measure_density_meet _ h₁.ennreal_ofReal h₂.ennreal_ofReal]
    congr 1
    funext x
    exact (Monotone.map_min (f:=ENNReal.ofReal) (fun _ _ h=>ENNReal.ofReal_le_ofReal h)).symm
  change fairPriorWeightedMeet a b c=∫ x,min (f x) (g x) ∂(a+b)
  unfold fairPriorWeightedMeet
  rw [←he₁,←he₂,hm]
  exact threshold_real_weight_mass _ (h₁.min h₂)
    (fun x=> ⟨le_min (hb₁ x).1 (hb₂ x).1,(min_le_left _ _).trans (hb₁ x).2⟩)

theorem fairPriorWeightedMeet_fairRisk (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b] :
    fairBinaryRisk a b = ∫ c in (0:ℝ)..1,fairPriorWeightedMeet a b c := by
  let p := fairBinaryPosterior a b
  let q := fun c : ℝ => min 1 (max c 0)
  let r := fun c x=>min (q c*p x) ((1-q c)*(1-p x))
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hq (c : ℝ) : q c∈Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩
  have hp := fairBinaryPosterior_bounds a b
  have hQ {c : ℝ} (hc : c∈Icc (0:ℝ) 1) : q c=c := by unfold q; rw [max_eq_left hc.1,min_eq_right hc.2]
  have hr : Measurable (uncurry r) := by
    dsimp [uncurry,r]
    have ha : Measurable (fun z : ℝ×S=>q z.1) :=
      (measurable_const.min (measurable_id.max measurable_const)).comp measurable_fst
    have hb : Measurable (p ∘ (Prod.snd : ℝ×S→S)) :=
      (fairBinaryPosterior_measurable a b).comp measurable_snd
    exact (ha.mul hb).min ((measurable_const.sub ha).mul (measurable_const.sub hb))
  have hR (z : ℝ×S) : uncurry r z∈Icc (0:ℝ) 1 := by
    refine ⟨le_min (mul_nonneg (hq z.1).1 (hp z.2).1)
      (mul_nonneg (sub_nonneg.mpr (hq z.1).2) (sub_nonneg.mpr (hp z.2).2)),?_⟩
    exact (min_le_left _ _).trans ((mul_le_of_le_one_right (hq z.1).1 (hp z.2).2).trans (hq z.1).2)
  letI : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Ioc]⟩
  have hI : Integrable (uncurry r) (ν.prod (a+b)) :=
    threshold_real_bounded_integrable _ hr hR
  have hrIn (x : S) : (∫ c,r c x ∂ν)=p x*(1-p x)/2 := by
    change (∫ c in Ioc (0:ℝ) 1,r c x)=_
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    refine (intervalIntegral.integral_congr (g:=fun c=>min (c*p x) ((1-c)*(1-p x))) ?_).trans
      (fairPriorIntegral_scalar (p x) (hp x))
    intro c hc
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hc
    dsimp [r]
    rw [hQ hc]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have hAE : fairPriorWeightedMeet a b =ᵐ[ν] (fun c=>∫ x,r c x ∂(a+b)) := by
    have hC : ∀ᵐ c ∂ν,c∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hC] with c hc
    have hc' : c∈Icc (0:ℝ) 1 := ⟨hc.1.le,hc.2⟩
    simpa only [r,hQ hc'] using fairPriorWeightedMeet_integral a b c hc'
  change fairBinaryRisk a b=∫ c,fairPriorWeightedMeet a b c ∂ν
  rw [integral_congr_ae hAE,integral_integral_swap hI]
  unfold fairBinaryRisk
  rw [←integral_div]
  exact integral_congr_ae (ae_of_all _ fun x=>(hrIn x).symm)

#print axioms fairPriorWeightedMeet_fairRisk
end FairBinaryIntegratedPrior

section FairBinaryBandDataProcessing
variable {S Ω I J : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable {P : I→Measure S} {T : J→Measure Ω}
variable {a b : Measure Ω} [IsFiniteMeasure a] [IsFiniteMeasure b]

lemma positiveBandArrow_smul_ofReal (D : PositiveBandArrow T P) (a : Measure Ω)
    [IsFiniteMeasure a] (t : ℝ) :
    letI := a.smul_finite (c:=ENNReal.ofReal t) ENNReal.ofReal_ne_top
    D.map (ENNReal.ofReal t • a)=ENNReal.ofReal t • D.map a := by
  letI := a.smul_finite (c:=ENNReal.ofReal t) ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure ((Real.toNNReal t : ℝ≥0∞) • a) := a.smul_finite ENNReal.coe_ne_top
  change D.map ((Real.toNNReal t : ℝ≥0∞) • a) = (Real.toNNReal t : ℝ≥0∞) • D.map a
  simpa only [ENNReal.smul_def,NNReal.smul_def] using D.smul (Real.toNNReal t) a

theorem fairPriorWeightedMeet_positiveArrow_mono (D : PositiveBandArrow T P)
    (hMass : ∀ (u : Measure Ω) [IsFiniteMeasure u], CountablyGeneratedAC T u→D.map u univ=u univ)
    (ha : CountablyGeneratedAC T a) (hb : CountablyGeneratedAC T b) (c : ℝ) :
    fairPriorWeightedMeet a b c≤fairPriorWeightedMeet (D.map a) (D.map b) c := by
  let u := ENNReal.ofReal c • a
  let v := ENNReal.ofReal (1-c) • b
  let w := u⊓v
  letI : IsFiniteMeasure u := a.smul_finite ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure v := b.smul_finite ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure w := inferInstanceAs (IsFiniteMeasure (u⊓v))
  letI : IsFiniteMeasure (D.map a) := D.finite a ha
  letI : IsFiniteMeasure (D.map b) := D.finite b hb
  letI : IsFiniteMeasure (ENNReal.ofReal c • D.map a) := (D.map a).smul_finite ENNReal.ofReal_ne_top
  have hw : CountablyGeneratedAC T w := (ha.smul _).mono (inf_le_left : w≤u)
  have hMono {x y : Measure Ω} [IsFiniteMeasure x] [IsFiniteMeasure y] (hxy : x≤y) :
      D.map x≤D.map y := by
    have he := (finiteDecoder_congr (D:=D.map) _ _ (Measure.sub_add_cancel_of_le hxy)).symm.trans (D.add (y-x) x)
    exact (show D.map x≤D.map (y-x)+D.map x from Measure.le_add_left le_rfl).trans_eq he.symm
  have hU : D.map w ≤ ENNReal.ofReal c • D.map a :=
    (hMono (inf_le_left : w≤u)).trans_eq (positiveBandArrow_smul_ofReal D a c)
  have hV : D.map w ≤ ENNReal.ofReal (1-c) • D.map b :=
    (hMono (inf_le_right : w≤v)).trans_eq (positiveBandArrow_smul_ofReal D b (1-c))
  change (w univ).toReal ≤ (((ENNReal.ofReal c • D.map a)⊓(ENNReal.ofReal (1-c) • D.map b)) univ).toReal
  rw [←hMass w hw]
  exact ENNReal.toReal_mono (by
    exact (lt_of_le_of_lt ((inf_le_left : (ENNReal.ofReal c • D.map a)⊓_ ≤
      ENNReal.ofReal c • D.map a) univ) (measure_lt_top _ univ)).ne) ((le_inf hU hV) univ)

theorem fairPriorWeightedMeet_integrable (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b] :
    IntegrableOn (fairPriorWeightedMeet a b) (Ioc (0:ℝ) 1) := by
  let c := fun t : ℝ=>min 1 (max t 0)
  let p := fairBinaryPosterior a b
  let f := fun t (x : S)=>min (c t*p x) ((1-c t)*(1-p x))
  have hc (x : ℝ) : c x∈Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩
  have hC : Measurable c := measurable_const.min (measurable_id.max measurable_const)
  have hP := fairBinaryPosterior_bounds a b
  have hF : Measurable (uncurry f) := by
    have ha := hC.comp (measurable_fst : Measurable (Prod.fst : ℝ×S→ℝ))
    have hb := (fairBinaryPosterior_measurable a b).comp (measurable_snd : Measurable (Prod.snd : ℝ×S→S))
    exact (ha.mul hb).min ((measurable_const.sub ha).mul (measurable_const.sub hb))
  have hIm (z : ℝ×S) : uncurry f z∈Icc (0:ℝ) 1 := by
    refine ⟨le_min (mul_nonneg (hc z.1).1 (hP z.2).1)
      (mul_nonneg (sub_nonneg.mpr (hc z.1).2) (sub_nonneg.mpr (hP z.2).2)),?_⟩
    exact (min_le_left _ _).trans ((mul_le_of_le_one_right (hc z.1).1 (hP z.2).2).trans (hc z.1).2)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  letI : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Ioc]⟩
  have hI : Integrable (uncurry f) (ν.prod (a+b)) := threshold_real_bounded_integrable _ hF hIm
  have hE : (fun t=>∫ x,f t x ∂(a+b)) =ᵐ[ν] fairPriorWeightedMeet a b := by
    have hC' : ∀ᵐ t ∂ν,t∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hC'] with t ht
    have ht' : t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    rw [fairPriorWeightedMeet_integral a b t ht']
    dsimp [f,c]
    rw [max_eq_left ht'.1,min_eq_right ht'.2]
  exact hI.integral_prod_left.congr hE

/-- Data processing for the actual arbitrary-measurable positive band
decoder; no probability kernel or output-space separability is assumed. -/
theorem fairBinaryRisk_positiveArrow_mono (D : PositiveBandArrow T P)
    (hMass : ∀ (u : Measure Ω) [IsFiniteMeasure u], CountablyGeneratedAC T u→D.map u univ=u univ)
    (ha : CountablyGeneratedAC T a) (hb : CountablyGeneratedAC T b) :
    fairBinaryRisk a b≤fairBinaryRisk (D.map a) (D.map b) := by
  letI : IsFiniteMeasure (D.map a) := D.finite a ha
  letI : IsFiniteMeasure (D.map b) := D.finite b hb
  simp only [fairPriorWeightedMeet_fairRisk,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  exact integral_mono (fairPriorWeightedMeet_integrable a b)
    (fairPriorWeightedMeet_integrable (D.map a) (D.map b))
    (fairPriorWeightedMeet_positiveArrow_mono D hMass ha hb)

#print axioms fairBinaryRisk_positiveArrow_mono
end FairBinaryBandDataProcessing

section CountableFairProbeSelection
variable {S B Y : Type*} [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)]
variable {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]
set_option linter.style.haveILetI false

def fairProbePatch (j : B→ℕ) (i : ℕ) : Set B := j ⁻¹' {i}

lemma fairProbePatch_measurable {j : B→ℕ} (hj : Measurable j) (i : ℕ) :
    MeasurableSet (fairProbePatch j i) := hj (measurableSet_singleton i)

lemma fairProbePatch_disjoint (j : B→ℕ) :
    Pairwise (Disjoint on fairProbePatch j) := by
  intro i k hik
  exact Set.disjoint_left.mpr (fun x hi hk=>hik (hi.symm.trans hk))

lemma fairProbePatch_iUnion (j : B→ℕ) :
    (⋃ i,fairProbePatch j i)=univ := by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  exact ⟨j x,rfl⟩

def fairProbePastings (P : Y→Measure S) (p : S→B) (r : ℕ→Y) (j : B→ℕ) : Measure S :=
  Measure.sum (fun i=>(P (r i)).restrict (p ⁻¹' fairProbePatch j i))

theorem fairProbePastings_map (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (r : ℕ→Y) (j : B→ℕ) (hj : Measurable j) :
    (fairProbePastings P p r j).map p=μ := by
  ext W hW
  rw [Measure.map_apply hp hW,fairProbePastings,Measure.sum_apply _ (hp hW)]
  have he (i : ℕ) : (P (r i)).restrict (p ⁻¹' fairProbePatch j i) (p ⁻¹' W) =
      μ (W∩fairProbePatch j i) := by
    rw [Measure.restrict_apply (hp hW),←preimage_inter,
      ←Measure.map_apply hp (hW.inter (fairProbePatch_measurable hj i)),hP]
  simp_rw [he]
  have hd : Pairwise (Disjoint on fun i=>W∩fairProbePatch j i) :=
    fun i k hik=>(fairProbePatch_disjoint j hik).mono inter_subset_right inter_subset_right
  rw [←measure_iUnion hd (fun i=>hW.inter (fairProbePatch_measurable hj i)),
    ←inter_iUnion,fairProbePatch_iUnion,inter_univ]

theorem fairProbePastings_cut (hp : Measurable p)
    (r : ℕ→Y) (j : B→ℕ) (hj : Measurable j) (i : ℕ) :
    (fairProbePastings P p r j).restrict (p ⁻¹' fairProbePatch j i) =
      (P (r i)).restrict (p ⁻¹' fairProbePatch j i) := by
  let W := fun k=>p ⁻¹' fairProbePatch j k
  have hW (k : ℕ) : MeasurableSet (W k) := hp (fairProbePatch_measurable hj k)
  change (Measure.sum (fun k=>(P (r k)).restrict (W k))).restrict (W i) = _
  rw [Measure.restrict_sum _ (hW i)]
  have hi : ((P (r i)).restrict (W i)).restrict (W i)=(P (r i)).restrict (W i) := by
    rw [Measure.restrict_restrict (hW i),inter_self]
  have hZero (k : ℕ) (hk : k≠i) : ((P (r k)).restrict (W k)).restrict (W i)=0 := by
    have hd : Disjoint (W i) (W k) := (fairProbePatch_disjoint j hk.symm).preimage p
    rw [Measure.restrict_restrict (hW i),hd.inter_eq,Measure.restrict_empty]
  ext A hA
  rw [Measure.sum_apply _ hA,tsum_eq_single i]
  · rw [hi]
  · intro k hk
    rw [hZero k hk]
    rfl

theorem exists_actual_fairProbePasting (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (r : ℕ→Y) (j : B→ℕ) (hj : Measurable j) :
    ∃ y, ∀ i,(P y).restrict (p ⁻¹' fairProbePatch j i) =
      (P (r i)).restrict (p ⁻¹' fairProbePatch j i) := by
  have h := fairProbePastings_map hp hP r j hj
  letI : IsFiniteMeasure (fairProbePastings P p r j) := measure_solidHull_finite hp h.le
  have hG : CountablyGeneratedAC P (fairProbePastings P p r j) :=
    CountablyGeneratedAC.sum fun i=>(CountablyGeneratedAC.generator P (r i)).mono Measure.restrict_le_self
  obtain ⟨y,hy⟩ := hFull _ hG h
  exact ⟨y,fun i=>hy ▸ fairProbePastings_cut hp r j hj i⟩

/-- The quantifiers permit only one pair per selector. In an application
one pastes its two actual states first, before doing any prior integral. -/
theorem countableFairProbeSup_integral_le (μ : Measure B) [IsFiniteMeasure μ]
    (g : ℕ→B→ℝ) (hg : ∀ i,Measurable (g i)) (hG : ∀ i x,g i x∈Icc (0:ℝ) 1)
    (ε : ℝ)
    (hBudget : ∀ (j : B→ℕ), Measurable j→(∫ x,g (j x) x ∂μ)≤ε) :
    (∫ x,⨆ i,g i x ∂μ)≤ε := by
  let e : B→ℝ := fun x=>⨆ i,g i x
  have he : Measurable e := Measurable.iSup hg
  have hB (x : B) : BddAbove (range fun i=>g i x) := ⟨1,by
    rintro _ ⟨i,rfl⟩
    exact (hG i x).2⟩
  have hE (x : B) : e x∈Icc (0:ℝ) 1 :=
    ⟨(hG 0 x).1.trans (le_ciSup (hB x) 0),ciSup_le fun i=>(hG i x).2⟩
  have hiE : Integrable e μ := threshold_real_bounded_integrable _ he hE
  by_contra hn
  let t := ((∫ x,e x ∂μ)-ε)/(2*(1+(μ univ).toReal))
  have ht : 0<t := by
    apply div_pos (sub_pos.mpr (lt_of_not_ge hn))
    positivity
  obtain ⟨j,hj,hJ⟩ := measurable_first_nat (E:=fun x i=>e x-t<g i x)
    (fun i=>measurableSet_lt (he.sub measurable_const) (hg i))
  have hs (x : B) : e x≤g (j x) x+t := by
    have hx : e x-t<e x := sub_lt_self _ ht
    have hp : ∃ i,e x-t<g i x := (lt_ciSup_iff (hB x)).mp hx
    linarith [hJ x hp]
  have hm : Measurable (fun x=>g (j x) x) := by
    have hP : Measurable (fun z : ℕ×B=>g z.1 z.2) :=
      measurable_from_prod_countable_right (fun i=>hg i)
    exact hP.comp (hj.prodMk measurable_id)
  have hi : Integrable (fun x=>g (j x) x) μ :=
    threshold_real_bounded_integrable _ hm fun x=>hG (j x) x
  have hh := integral_mono hiE (hi.add (integrable_const t)) hs
  change (∫ x,e x ∂μ) ≤ ∫ x,g (j x) x+t ∂μ at hh
  rw [integral_add hi (integrable_const t),integral_const,smul_eq_mul,measureReal_def] at hh
  have hNum : t*(2*(1+(μ univ).toReal))=(∫ x,e x ∂μ)-ε := by
    dsimp [t]
    exact div_mul_cancel₀ _ (by positivity)
  have hnneg : 0≤t*(μ univ).toReal := mul_nonneg ht.le ENNReal.toReal_nonneg
  have hb := hBudget j hj
  nlinarith

#print axioms exists_actual_fairProbePasting
#print axioms countableFairProbeSup_integral_le
end CountableFairProbeSelection

section FairProbeActualBudget
variable {S B Y : Type*} [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)]
variable {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]

/-- Locality of an actual finite gain measure, tested on all original
measurable patches, not only a chosen collection of probe sections. -/
def FairGainLocal (P : Y→Measure S) (p : S→B) (G : Y→Y→Measure B) : Prop :=
  ∀ (i j i' j' : Y) (W : Set B), MeasurableSet W →
    (P i).restrict (p ⁻¹' W) = (P i').restrict (p ⁻¹' W) →
    (P j).restrict (p ⁻¹' W) = (P j').restrict (p ⁻¹' W) → G i j W=G i' j' W

theorem actualFairProbeGain_onePair (hp : Measurable p)
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (G : Y→Y→Measure B) (hG : ∀ i j,G i j≤μ) (hLoc : FairGainLocal P p G)
    (r s : ℕ→Y) (j : B→ℕ) (hj : Measurable j) :
    ∃ y z,(∫ x,clippedUnitDensity μ (G (r (j x)) (s (j x))) x ∂μ)=(G y z univ).toReal := by
  obtain ⟨y,hy⟩ := exists_actual_fairProbePasting hp hP hFull r j hj
  obtain ⟨z,hz⟩ := exists_actual_fairProbePasting hp hP hFull s j hj
  let g := fun i=>clippedUnitDensity μ (G (r i) (s i))
  let f := fun x=>g (j x) x
  have hF : Measurable f := by
    have hM : Measurable (fun z : ℕ×B=>g z.1 z.2) :=
      measurable_from_prod_countable_right (fun i=>show Measurable (g i) from clippedUnitDensity_measurable _ _)
    exact hM.comp (hj.prodMk measurable_id)
  have hF' (x : B) : f x∈Icc (0:ℝ) 1 := clippedUnitDensity_bounds _ _ _
  have hRep : μ.withDensity (fun x=>ENNReal.ofReal (f x))=G y z := by
    ext W hW
    let C := fun i=>W∩fairProbePatch j i
    have hC (i : ℕ) : MeasurableSet (C i) := hW.inter (fairProbePatch_measurable hj i)
    have hDisj : Pairwise (Disjoint on C) :=
      fun i k hik=>(fairProbePatch_disjoint j hik).mono inter_subset_right inter_subset_right
    have hUnion : (⋃ i,C i)=W := by
      dsimp [C]
      rw [←inter_iUnion,fairProbePatch_iUnion,inter_univ]
    rw [←hUnion,measure_iUnion hDisj hC,measure_iUnion hDisj hC]
    congr 1
    funext i
    have hCutY : (P y).restrict (p ⁻¹' C i) = (P (r i)).restrict (p ⁻¹' C i) := by
      change (P y).restrict (p ⁻¹' (W∩fairProbePatch j i))=_
      have hh := congrArg (fun a : Measure S=>a.restrict (p ⁻¹' W)) (hy i)
      simpa only [Measure.restrict_restrict (hp hW),←preimage_inter] using hh
    have hCutZ : (P z).restrict (p ⁻¹' C i) = (P (s i)).restrict (p ⁻¹' C i) := by
      change (P z).restrict (p ⁻¹' (W∩fairProbePatch j i))=_
      have hh := congrArg (fun a : Measure S=>a.restrict (p ⁻¹' W)) (hz i)
      simpa only [Measure.restrict_restrict (hp hW),←preimage_inter] using hh
    rw [hLoc y z (r i) (s i) (C i) (hC i) hCutY hCutZ,
      ←clippedUnitDensity_rep μ (G (r i) (s i)) (hG (r i) (s i)),
      withDensity_apply _ (hC i),withDensity_apply _ (hC i)]
    apply setLIntegral_congr_fun (hC i)
    intro x hx
    have hjx : j x=i := hx.2
    change ENNReal.ofReal (g (j x) x)=ENNReal.ofReal (g i x)
    rw [hjx]
  refine ⟨y,z,?_⟩
  rw [←hRep]
  exact (threshold_real_weight_mass _ hF hF').symm

theorem actualFairProbeGain_sup_budget (hp : Measurable p)
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (G : Y→Y→Measure B) (hG : ∀ i j,G i j≤μ) (hLoc : FairGainLocal P p G)
    (r s : ℕ→Y) (ε : ℝ) (hBudget : ∀ y z,(G y z univ).toReal≤ε) :
    (∫ x,⨆ i,clippedUnitDensity μ (G (r i) (s i)) x ∂μ)≤ε := by
  apply countableFairProbeSup_integral_le μ (fun i=>clippedUnitDensity μ (G (r i) (s i)))
    (fun _=>clippedUnitDensity_measurable _ _) (fun _ _=>clippedUnitDensity_bounds _ _ _) ε
  intro j hj
  obtain ⟨y,z,h⟩ := actualFairProbeGain_onePair hp hP hFull G hG hLoc r s j hj
  exact h.trans_le (hBudget y z)

#print axioms actualFairProbeGain_sup_budget
end FairProbeActualBudget

section FairGainFactory
universe us uo ub uy
variable {S : Type us} {B : Type ub} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ y,IsFiniteMeasure (P y)] [∀ y,IsFiniteMeasure (T y)]
variable {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

def sourceFairProbeLoss (P : Y→Measure S) (p : S→B) (y z : Y) : Measure B :=
  (fairBinaryLossMeasure (P y) (P z)).map p

instance sourceFairProbeLoss_finite (y z : Y) :
    IsFiniteMeasure (sourceFairProbeLoss P p y z) := Measure.isFiniteMeasure_map _ _

theorem sourceFairProbeLoss_cut (hp : Measurable p) (y z : Y) {W : Set B} (hW : MeasurableSet W) :
    (sourceFairProbeLoss P p y z W).toReal =
      fairBinaryRisk ((P y).restrict (p ⁻¹' W)) ((P z).restrict (p ⁻¹' W)) := by
  rw [sourceFairProbeLoss,Measure.map_apply hp hW,←Measure.restrict_apply_univ,
    fairBinaryLossMeasure_restrict _ _ (hp hW),fairBinaryLossMeasure_mass]

theorem sourceFairProbeLoss_mass (hp : Measurable p) (y z : Y) :
    (sourceFairProbeLoss P p y z univ).toReal =fairBinaryRisk (P y) (P z) := by
  simpa only [preimage_univ,Measure.restrict_univ] using
    sourceFairProbeLoss_cut hp y z MeasurableSet.univ

theorem fairBinaryLossMeasure_le_half (a b : Measure S) : fairBinaryLossMeasure a b≤(2:ℝ≥0∞)⁻¹ • (a+b) := by
  rw [←withDensity_const]
  apply withDensity_mono
  apply ae_of_all
  intro x
  have hx:=fairBinaryPosterior_bounds a b x
  have hy := (mul_le_of_le_one_right hx.1 (sub_le_self 1 hx.1)).trans hx.2
  have hh : fairBinaryLossDensity a b x ≤ (1/2:ℝ) := by
    unfold fairBinaryLossDensity
    linarith
  exact (ENNReal.ofReal_le_ofReal hh).trans_eq (by
    rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num)

theorem sourceFairProbeLoss_le_base (hp : Measurable p) (hP : ∀ y,(P y).map p=μ) (y z : Y) :
    sourceFairProbeLoss P p y z≤μ := by
  unfold sourceFairProbeLoss
  apply (Measure.map_mono (fairBinaryLossMeasure_le_half (P y) (P z)) hp).trans_eq
  rw [Measure.map_smul _ hp.aemeasurable,Measure.map_add _ _ hp,hP,hP,
    ← two_smul ℝ≥0∞ μ,smul_smul,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_smul]

/-- Common subroutine for the two decoders. The positive, physical
gain law uses countably additive original and encoded loss measures. -/
theorem actualFairGain_from_loss (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (L : Y→Y→Measure B) [∀ i j, IsFiniteMeasure (L i j)]
    (hLe : ∀ i j,L i j≤sourceFairProbeLoss P p i j)
    (hLoc : FairGainLocal P p L)
    (hMass : ∀ i j,(L i j univ).toReal=fairBinaryRisk (T i) (T j)) :
    let G := fun i j=>sourceFairProbeLoss P p i j - L i j
    (∀ i j,G i j≤μ) ∧ FairGainLocal P p G ∧
      ∀ i j,(G i j univ).toReal=fairBinaryRisk (P i) (P j)-fairBinaryRisk (T i) (T j) := by
  refine ⟨fun i j=>Measure.sub_le.trans (sourceFairProbeLoss_le_base hp hP i j),?_,?_⟩
  · intro i j i' j' W hW hi hj
    simp only [Measure.sub_apply hW (hLe i j),Measure.sub_apply hW (hLe i' j'),
      hLoc i j i' j' W hW hi hj]
    congr 1
    apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
    rw [sourceFairProbeLoss_cut hp _ _ hW,sourceFairProbeLoss_cut hp _ _ hW,hi,hj]
  · intro i j
    rw [Measure.sub_apply MeasurableSet.univ (hLe i j),
      ENNReal.toReal_sub_of_le (hLe i j univ) (measure_ne_top _ _),
      sourceFairProbeLoss_mass hp i j,hMass]

def unmarkedFairProbeLoss (hp : Measurable p) (D : PositiveBandArrow T P)
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map) (i j : Y) : Measure B :=
  (D.map (fairBinaryLossMeasure (T i) (T j))).map p

theorem unmarkedFairProbeLoss_exact (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    {D : PositiveBandArrow T P} {A : PartialRowRepresentation P T p} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp μ T D.map D.toSignedLinear E)
    (i j : Y) {W : Set B} (hW : MeasurableSet W) :
    (unmarkedFairProbeLoss hp D hD i j W).toReal=
      fairBinaryRisk (E ((P i).restrict (p ⁻¹' W))) (E ((P j).restrict (p ⁻¹' W))) := by
  let hu (y : Y) : InMeasureSolidHull P p μ (P y) := ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩
  have h := unmarked_fairBinaryRisk_actualReadout hp hD hA hE (hu i) (hu j) (hp hW)
  unfold unmarkedFairProbeLoss
  simpa only [Measure.map_apply hp hW,hE.row] using h

theorem unmarkedFairProbeLoss_source_le (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    {D : PositiveBandArrow T P} {A : PartialRowRepresentation P T p} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp μ T D.map D.toSignedLinear E)
    (i j : Y) :
    unmarkedFairProbeLoss hp D hD i j≤sourceFairProbeLoss P p i j := by
  let hu (y : Y) : InMeasureSolidHull P p μ (P y) := ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩
  letI : IsFiniteMeasure (D.map (fairBinaryLossMeasure (T i) (T j))) :=
    D.finite _ (((CountablyGeneratedAC.generator T i).add
      (CountablyGeneratedAC.generator T j)).mono (fairBinaryLossMeasure_le _ _))
  letI : IsFiniteMeasure (unmarkedFairProbeLoss hp D hD i j) := Measure.isFiniteMeasure_map _ _
  apply Measure.le_iff.mpr
  intro W hW
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [unmarkedFairProbeLoss_exact hp hP hD hA hE i j hW,sourceFairProbeLoss_cut hp i j hW]
  let a := (P i).restrict (p ⁻¹' W)
  let b := (P j).restrict (p ⁻¹' W)
  have ha : InMeasureSolidHull P p μ a := (hu i).downward hp Measure.restrict_le_self
  have hb : InMeasureSolidHull P p μ b := (hu j).downward hp Measure.restrict_le_self
  letI : IsFiniteMeasure (E a) := hE.finite a ha
  letI : IsFiniteMeasure (E b) := hE.finite b hb
  simpa only [a,b,hE.recover _ ha,hE.recover _ hb] using
    (fairBinaryRisk_positiveArrow_mono D hD.imageMass (hE.image a ha) (hE.image b hb))

theorem unmarkedFairProbeLoss_local (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    {D : PositiveBandArrow T P} {A : PartialRowRepresentation P T p} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp μ T D.map D.toSignedLinear E) :
    FairGainLocal P p (unmarkedFairProbeLoss hp D hD) := by
  intro i j i' j' W hW hi hj
  have hFi : IsFiniteMeasure (unmarkedFairProbeLoss hp D hD i j) :=
    isFiniteMeasure_of_le _ (unmarkedFairProbeLoss_source_le hp hP hD hA hE i j)
  have hFj : IsFiniteMeasure (unmarkedFairProbeLoss hp D hD i' j') :=
    isFiniteMeasure_of_le _ (unmarkedFairProbeLoss_source_le hp hP hD hA hE i' j')
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [unmarkedFairProbeLoss_exact hp hP hD hA hE i j hW,
    unmarkedFairProbeLoss_exact hp hP hD hA hE i' j' hW,hi,hj]

theorem unmarked_actualFairGain (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    {D : PositiveBandArrow T P} {A : PartialRowRepresentation P T p} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp μ T D.map D.toSignedLinear E) :
    let G := fun i j=>sourceFairProbeLoss P p i j-unmarkedFairProbeLoss hp D hD i j
    (∀ i j,G i j≤μ) ∧ FairGainLocal P p G ∧
      ∀ i j,(G i j univ).toReal=fairBinaryRisk (P i) (P j)-fairBinaryRisk (T i) (T j) := by
  let L := unmarkedFairProbeLoss hp D hD
  have hLe := unmarkedFairProbeLoss_source_le hp hP hD hA hE
  letI (i j : Y) : IsFiniteMeasure (L i j) := isFiniteMeasure_of_le _ (hLe i j)
  apply actualFairGain_from_loss hp hP L hLe (unmarkedFairProbeLoss_local hp hP hD hA hE)
  intro i j
  simpa only [L,preimage_univ,Measure.restrict_univ,hE.row] using
    unmarkedFairProbeLoss_exact hp hP hD hA hE i j MeasurableSet.univ

#print axioms unmarked_actualFairGain

def markedFairProbeLoss (T : Y→Measure Ω) (q : Ω→B) (i j : Y) : Measure B :=
  (fairBinaryLossMeasure (T i) (T j)).map q

instance markedFairProbeLoss_finite (q : Ω→B) (i j : Y) :
    IsFiniteMeasure (markedFairProbeLoss T q i j) := Measure.isFiniteMeasure_map _ _

theorem markedFairProbeLoss_exact (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) {D E}
    (hE : MarkedGlobalNonlinearSpec P T p q μ D E)
    (i j : Y) {W : Set B} (hW : MeasurableSet W) :
    (markedFairProbeLoss T q i j W).toReal=
      fairBinaryRisk (E ((P i).restrict (p ⁻¹' W))) (E ((P j).restrict (p ⁻¹' W))) := by
  let hu (y : Y) : InMeasureSolidHull P p μ (P y) := ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩
  simpa only [markedFairProbeLoss,hE.row] using
    marked_fairBinaryRisk_actualReadout hp hq hE (hu i) (hu j) hW

theorem markedFairProbeLoss_source_le (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) {D : PositiveBandArrow T P} {E}
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D.map)
    (hE : MarkedGlobalNonlinearSpec P T p q μ D.map E)
    (i j : Y) :
    markedFairProbeLoss T q i j≤sourceFairProbeLoss P p i j := by
  let hu (y : Y) : InMeasureSolidHull P p μ (P y) := ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩
  apply Measure.le_iff.mpr
  intro W hW
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [markedFairProbeLoss_exact hp hq hP hE i j hW,sourceFairProbeLoss_cut hp i j hW]
  let a := (P i).restrict (p ⁻¹' W)
  let b := (P j).restrict (p ⁻¹' W)
  have ha : InMeasureSolidHull P p μ a := (hu i).downward hp Measure.restrict_le_self
  have hb : InMeasureSolidHull P p μ b := (hu j).downward hp Measure.restrict_le_self
  letI : IsFiniteMeasure (E a) := hE.finite a ha
  letI : IsFiniteMeasure (E b) := hE.finite b hb
  simpa only [a,b,hE.recover _ ha,hE.recover _ hb] using
    (fairBinaryRisk_positiveArrow_mono D (hD.mass hp hq) (hE.mem a ha) (hE.mem b hb))

theorem markedFairProbeLoss_local (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) {D E} (hE : MarkedGlobalNonlinearSpec P T p q μ D E) :
    FairGainLocal P p (markedFairProbeLoss T q) := by
  intro i j i' j' W hW hi hj
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [markedFairProbeLoss_exact hp hq hP hE i j hW,
    markedFairProbeLoss_exact hp hq hP hE i' j' hW,hi,hj]

theorem marked_actualFairGain (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) {D : PositiveBandArrow T P} {E}
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D.map)
    (hE : MarkedGlobalNonlinearSpec P T p q μ D.map E) :
    let G := fun i j=>sourceFairProbeLoss P p i j-markedFairProbeLoss T q i j
    (∀ i j,G i j≤μ) ∧ FairGainLocal P p G ∧
      ∀ i j,(G i j univ).toReal=fairBinaryRisk (P i) (P j)-fairBinaryRisk (T i) (T j) := by
  apply actualFairGain_from_loss hp hP (markedFairProbeLoss T q)
    (markedFairProbeLoss_source_le hp hq hP hD hE) (markedFairProbeLoss_local hp hq hP hE)
  intro i j
  simpa only [preimage_univ,Measure.restrict_univ,hE.row] using
    markedFairProbeLoss_exact hp hq hP hE i j MeasurableSet.univ

#print axioms marked_actualFairGain
end FairGainFactory

section FairBinaryEncoderCountableBudget
universe us uo ub uy
variable {S : Type us} {B : Type ub} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ y,IsFiniteMeasure (P y)] [∀ y,IsFiniteMeasure (T y)]
variable {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]

theorem unmarked_fairBinaryEncoder_countable_budget (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    {D : PositiveBandArrow T P} {A : PartialRowRepresentation P T p} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp μ T D.map D.toSignedLinear E)
    (r s : ℕ→Y) (ε : ℝ)
    (hε : ∀ i j,fairBinaryRisk (P i) (P j)-fairBinaryRisk (T i) (T j)≤ε) :
    let G := fun i j=>sourceFairProbeLoss P p i j-unmarkedFairProbeLoss hp D hD i j
    (∫ x,⨆ i,clippedUnitDensity μ (G (r i) (s i)) x ∂μ)≤ε := by
  obtain ⟨hG,hL,hM⟩ := unmarked_actualFairGain hp hP hD hA hE
  exact actualFairProbeGain_sup_budget hp hP hFull _ hG hL r s ε
    (fun i j=>(hM i j).trans_le (hε i j))

theorem marked_fairBinaryEncoder_countable_budget (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {D : PositiveBandArrow T P} {E}
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D.map)
    (hE : MarkedGlobalNonlinearSpec P T p q μ D.map E)
    (r s : ℕ→Y) (ε : ℝ)
    (hε : ∀ i j,fairBinaryRisk (P i) (P j)-fairBinaryRisk (T i) (T j)≤ε) :
    let G := fun i j=>sourceFairProbeLoss P p i j-markedFairProbeLoss T q i j
    (∫ x,⨆ i,clippedUnitDensity μ (G (r i) (s i)) x ∂μ)≤ε := by
  obtain ⟨hG,hL,hM⟩ := marked_actualFairGain hp hq hP hD hE
  exact actualFairProbeGain_sup_budget hp hP hFull _ hG hL r s ε
    (fun i j=>(hM i j).trans_le (hε i j))

#print axioms unmarked_fairBinaryEncoder_countable_budget
#print axioms marked_fairBinaryEncoder_countable_budget
end FairBinaryEncoderCountableBudget

section CountableProbeEnvelope
variable {B I : Type*} [MeasurableSpace B] [Nonempty I]
set_option maxHeartbeats 650000

/-- A countable maximizing family of real, genuine probes controls every
probe a.e. No separability of the class of probes or the base is assumed. -/
theorem fairCountableProbeEnvelope (μ : Measure B) [IsFiniteMeasure μ]
    (f : I→B→ℝ) (hf : ∀ i,Measurable (f i)) (hF : ∀ i x,f i x∈Icc (0:ℝ) 1)
    {ε : ℝ} (h : ∀ r : ℕ→I,(∫ x,⨆ n,f (r n) x ∂μ)≤ε) :
    ∃ r : ℕ→I, ∀ i, f i ≤ᵐ[μ] (fun x=>⨆ n,f (r n) x) := by
  let g (r : ℕ→I) (x : B) := ⨆ n,f (r n) x
  let V (r : ℕ→I) := ∫ x,g r x ∂μ
  have hDb (r : ℕ→I) (x : B) : BddAbove (range (fun n=>f (r n) x)) :=
    ⟨1,by rintro _ ⟨n,rfl⟩; exact (hF _ _).2⟩
  have hG (r : ℕ→I) (x : B) : g r x∈Icc (0:ℝ) 1 :=
    ⟨(hF (r 0) x).1.trans (le_ciSup (hDb r x) 0),ciSup_le (fun n=>(hF (r n) x).2)⟩
  have hM (r : ℕ→I) : Measurable (g r) := Measurable.iSup (fun n=>hf (r n))
  have hI (r : ℕ→I) : Integrable (g r) μ := threshold_real_bounded_integrable _ (hM r) (hG r)
  let S := range V
  have hSN : S.Nonempty := range_nonempty V
  have hSB : BddAbove S := ⟨ε,by rintro _ ⟨q,rfl⟩; exact h q⟩
  let a := sSup S
  have hSeq (n : ℕ) : ∃ r : ℕ→I,a-1/(n+1:ℝ)<V r := by
    have he : (0:ℝ)<1/(n+1:ℝ) := by positivity
    obtain ⟨c,⟨r,rfl⟩,hc⟩ := exists_lt_of_lt_csSup hSN (sub_lt_self a he)
    exact ⟨r,hc⟩
  choose r hr using hSeq
  let R (k : ℕ) := r (Nat.unpair k).1 (Nat.unpair k).2
  have hVa : V R≤a := le_csSup hSB (mem_range_self R)
  have hRV (n : ℕ) : V (r n)≤V R := by
    apply integral_mono (hI _) (hI _)
    intro x
    apply ciSup_le
    intro m
    convert le_ciSup (hDb R x) (Nat.pair n m) using 1
    simp [R,Nat.unpair_pair]
  have hRa : V R=a := by
    apply hVa.antisymm
    by_contra! hLt
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hLt)
    linarith [hr n,hRV n]
  refine ⟨R,fun i=>?_⟩
  let Ri : ℕ→I := fun n=>match n with | 0=>i | k+1=>R k
  have hRRi (x : B) : g R x≤g Ri x := by
    apply ciSup_le
    intro n
    exact le_ciSup (hDb Ri x) (n+1)
  have hV' : V Ri≤V R := (le_csSup hSB (mem_range_self Ri)).trans_eq hRa.symm
  have hEq := (integral_eq_iff_of_ae_le (hI R) (hI Ri) (ae_of_all μ hRRi)).mp
    ((integral_mono (hI R) (hI Ri) hRRi).antisymm hV')
  filter_upwards [hEq] with x hx
  exact (le_ciSup (hDb Ri x) 0).trans_eq hx.symm

#print axioms fairCountableProbeEnvelope
end CountableProbeEnvelope

section GlobalFairProbeBudget
universe ub uy us uo
variable {B : Type ub} {Y : Type uy} {S : Type us} {Ω : Type uo} [MeasurableSpace B] [MeasurableSpace S] [MeasurableSpace Ω] [Nonempty Y]
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairGlobalGainBudget_of_countable (μ : Measure B) [IsFiniteMeasure μ]
    (G : Y→Y→Measure B) (hD : ∀ i j,G i j≤μ)
    (ε : ℝ) (hP : ∀ r s : ℕ→Y,
      (∫ x,⨆ n,clippedUnitDensity μ (G (r n) (s n)) x ∂μ)≤ε) :
    ∃ θ : Measure B, θ≤μ ∧ (θ univ).toReal≤ε ∧ ∀ i j,G i j≤θ := by
  let f : (Y×Y)→B→ℝ := fun i=>clippedUnitDensity μ (G i.1 i.2)
  have hf (i : Y×Y) : Measurable (f i) := clippedUnitDensity_measurable _ _
  have hF (i : Y×Y) (x : B) : f i x∈Icc (0:ℝ) 1 := clippedUnitDensity_bounds _ _ _
  have hR (q : ℕ→Y×Y) : (∫ x,⨆ n,f (q n) x ∂μ)≤ε := hP (Prod.fst ∘ q) (Prod.snd ∘ q)
  obtain ⟨r,hR'⟩ := fairCountableProbeEnvelope μ f hf hF hR
  let e := fun x=>⨆ n,f (r n) x
  have he : Measurable e := Measurable.iSup (fun n=>hf (r n))
  have he' (x : B) : e x∈Icc (0:ℝ) 1 := by
    have hB : BddAbove (Set.range (fun n=>f (r n) x)) := ⟨1,by rintro _ ⟨n,rfl⟩; exact (hF _ _).2⟩
    exact ⟨(hF (r 0) x).1.trans (le_ciSup hB 0),ciSup_le (fun n=>(hF _ _).2)⟩
  let θ := μ.withDensity (fun x=>ENNReal.ofReal (e x))
  refine ⟨θ,?_,?_,?_⟩
  · exact (withDensity_mono (g:=fun _=>1) (ae_of_all _ (fun x=>by
      simpa using ENNReal.ofReal_le_ofReal (he' x).2))).trans_eq withDensity_one
  · exact (threshold_real_weight_mass μ he he').trans_le (hR r)
  · intro i j
    rw [←clippedUnitDensity_rep μ (G i j) (hD i j)]
    exact withDensity_mono ((hR' (i,j)).mono (fun x hx=>ENNReal.ofReal_le_ofReal hx))

section Actual
variable (P : Y→Measure S) (T : Y→Measure Ω)
variable [∀ y,IsFiniteMeasure (P y)] [∀ y,IsFiniteMeasure (T y)]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
universe u₀ u₁

theorem unmarked_fairEncoder_globalGain
    (hp : Measurable p) (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {D : PositiveBandArrow T P} {A : PartialRowRepresentation P T p} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp μ T D.map D.toSignedLinear E)
    (ε : ℝ) (hε : ∀ i j,fairBinaryRisk (P i) (P j)-fairBinaryRisk (T i) (T j)≤ε) :
    ∃ θ : Measure B, θ≤μ ∧ (θ univ).toReal≤ε ∧
      ∀ i j,sourceFairProbeLoss P p i j-unmarkedFairProbeLoss hp D hD i j≤θ := by
  obtain ⟨hG,hL,hM⟩ := unmarked_actualFairGain hp hP hD hA hE
  exact fairGlobalGainBudget_of_countable μ _ hG ε
    (fun r s=>unmarked_fairBinaryEncoder_countable_budget hp hP hFull hD hA hE r s ε hε)

theorem marked_fairEncoder_globalGain (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {D : PositiveBandArrow T P} {E}
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D.map)
    (hE : MarkedGlobalNonlinearSpec P T p q μ D.map E)
    (ε : ℝ) (hε : ∀ i j,fairBinaryRisk (P i) (P j)-fairBinaryRisk (T i) (T j)≤ε) :
    ∃ θ : Measure B, θ≤μ ∧ (θ univ).toReal≤ε ∧
      ∀ i j,sourceFairProbeLoss P p i j-markedFairProbeLoss T q i j≤θ := by
  obtain ⟨hG,hL,hM⟩ := marked_actualFairGain hp hq hP hD hE
  exact fairGlobalGainBudget_of_countable μ _ hG ε
    (fun r s=>marked_fairBinaryEncoder_countable_budget hp hq hP hFull hD hE r s ε hε)
end Actual

#print axioms unmarked_fairEncoder_globalGain
#print axioms marked_fairEncoder_globalGain
end GlobalFairProbeBudget

open Filter Function

section BalancedBinaryForest
variable {ι E : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

def finiteVectorCut (F : Finset ι) (p : ι→ℝ) (i : ι) : ℝ :=
  if i∈F then p i else 0

def finiteVectorUnit (i : ι) : ι→ℝ := finiteVectorCut {i} (fun _=>1)

def finiteVectorAffine (Q : (ι→ℝ)→E) (F : Finset ι) (p : ι→ℝ) : E :=
  ∑ i∈F,(p i) • Q (finiteVectorUnit i)

def finiteVectorProbability (F : Finset ι) (p : ι→ℝ) : Prop :=
  (∀ i,0≤p i) ∧ (∀ i∉F,p i=0) ∧ ∑ i∈F,p i=1

lemma finiteVectorCut_nonneg (F : Finset ι) {p : ι→ℝ} (h : ∀ i,0≤p i) :
    ∀ i,0≤finiteVectorCut F p i := fun i => by
  by_cases hi : i∈F <;> simp [finiteVectorCut,hi,h i]

lemma finiteVectorCut_outside {F : Finset ι} {p : ι→ℝ} :
    ∀ i∉F,finiteVectorCut F p i=0 := fun i hi=>if_neg hi

lemma finiteVectorSum_cut (F : Finset ι) (p : ι→ℝ) :
    ∑ i∈F,finiteVectorCut F p i=∑ i∈F,p i :=
  Finset.sum_congr rfl fun i hi=>if_pos hi

lemma finiteVectorAffine_cut (Q : (ι→ℝ)→E) (F : Finset ι) (p : ι→ℝ) :
    finiteVectorAffine Q F (finiteVectorCut F p)=finiteVectorAffine Q F p :=
  Finset.sum_congr rfl fun i hi=>by rw [finiteVectorCut,if_pos hi]

lemma finiteVectorAffine_smul (Q : (ι→ℝ)→E) (F : Finset ι) (p : ι→ℝ) (t : ℝ) :
    finiteVectorAffine Q F (t • p)=t • finiteVectorAffine Q F p := by
  unfold finiteVectorAffine
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _=>by rw [Pi.smul_apply,smul_eq_mul,mul_smul])

lemma finiteVectorCut_split {p : ι→ℝ} {F U : Finset ι} (hF : F⊆U)
    (h : ∀ i∉U,p i=0) :
    finiteVectorCut F p + finiteVectorCut (U\F) p = p := by
  ext i
  by_cases hi : i∈F
  · have hz : i∉U\F := fun hj=>(Finset.mem_sdiff.mp hj).2 hi
    simp [finiteVectorCut,hi,hz]
  · by_cases hj : i∈U
    · have hz : i∈U\F := Finset.mem_sdiff.mpr ⟨hj,hi⟩
      simp [finiteVectorCut,hi,hz]
    · have hz : i∉U\F := fun hk=>hj (Finset.mem_sdiff.mp hk).1
      simp [finiteVectorCut,hi,hz,h i hj]

lemma finiteVectorAffine_split (Q : (ι→ℝ)→E) {p : ι→ℝ} {F U : Finset ι} (hF : F⊆U) :
    finiteVectorAffine Q F p+finiteVectorAffine Q (U\F) p=finiteVectorAffine Q U p := by
  unfold finiteVectorAffine
  rw [add_comm,Finset.sum_sdiff hF]

lemma finiteVectorNormalize (F : Finset ι) (p : ι→ℝ) (hn : ∀ i,0≤p i)
    {t : ℝ} (ht : 0<t) (hSum : ∑ i∈F,p i=t) :
    finiteVectorProbability F (t⁻¹ • finiteVectorCut F p) := by
  refine ⟨fun i=>?_,fun i hi=>?_,?_⟩
  · simpa only [Pi.smul_apply,smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr ht.le) (finiteVectorCut_nonneg F hn i)
  · simp [Pi.smul_apply,finiteVectorCut,hi]
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,finiteVectorSum_cut,hSum]
    exact inv_mul_cancel₀ ht.ne'

lemma finiteVectorCut_zero {F : Finset ι} {p : ι→ℝ} (hn : ∀ i,0≤p i)
    (hSum : ∑ i∈F,p i=0) :
    finiteVectorCut F p=0 := by
  ext i
  by_cases hi : i∈F
  · exact (if_pos hi).trans
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _=>hn j)).mp hSum i hi)
  · exact if_neg hi

lemma finiteVectorProbability_singleton {p : ι→ℝ} {i : ι}
    (hp : finiteVectorProbability {i} p) :
    p=finiteVectorUnit i := by
  ext j
  by_cases h : j=i
  · subst j
    simpa [finiteVectorUnit,finiteVectorCut] using hp.2.2
  · have hj : j∉({i}:Finset ι) := by simpa
    simp [finiteVectorUnit,finiteVectorCut,hj,hp.2.1 j hj]

/-- The two weights are the actual child masses. The cost per tree
level is at most twice the proper-support scaling defect. -/
theorem finiteVectorBalancedGaugeInterpolation
    (N : E→ℝ) (hN₀ : N 0=0) (hNadd : ∀ x y,N (x+y)≤N x+N y)
    (hNsmul : ∀ (t : ℝ),0≤t→∀ x,N (t • x)=t*N x)
    (Q : (ι→ℝ)→E) (U : Finset ι) (b : ℝ) (hb : 0≤b) (hZero : Q 0=0)
    (hAdd : ∀ (F : Finset ι) (p : ι→ℝ), finiteVectorProbability F p →
      ∀ A⊆F,Q p=Q (finiteVectorCut A p)+Q (finiteVectorCut (F\A) p))
    (hScale : ∀ (F : Finset ι), F⊆U → F.card<U.card →
      ∀ p,finiteVectorProbability F p→∀ t∈Icc (0:ℝ) 1,
        N (Q (t • p)-t • Q p)≤b)
    (d : ℕ) :
    ∀ F : Finset ι, F⊆U → F.card≤2^d →
      ∀ p, finiteVectorProbability F p →
        N (Q p-finiteVectorAffine Q F p)≤2*(d:ℝ)*b := by
  induction d with
  | zero =>
      intro F hFU hCard p hp
      have hNonempty : F.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h] at hp
        simp [finiteVectorProbability] at hp
      have h : F.card=1 := by
        simpa using (show F.card=1 from by
          have hp' := Finset.card_pos.mpr hNonempty
          simp only [pow_zero] at hCard
          omega)
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
      rw [finiteVectorProbability_singleton hp]
      simp [finiteVectorAffine,finiteVectorUnit,finiteVectorCut,hN₀]
  | succ d ih =>
      intro F hFU hCard p hp
      by_cases hSmall : F.card≤2^d
      · exact (ih F hFU hSmall p hp).trans (by
          push_cast
          nlinarith)
      have hbig : 2^d<F.card := lt_of_not_ge hSmall
      obtain ⟨A,hAF,hA⟩ := Finset.exists_subset_card_eq hbig.le
      let B := F\A
      have hBF : B⊆F := Finset.sdiff_subset
      have hB : B.card=F.card-2^d := by
        dsimp [B]
        rw [Finset.card_sdiff_of_subset hAF,hA]
      have hPow : 0<2^d := pow_pos (by decide) _
      have hBA : B.card≤2^d := by rw [pow_succ] at hCard; omega
      have hProperA : A.card<U.card := (hA ▸ hbig).trans_le (Finset.card_le_card hFU)
      have hProperB : B.card<U.card := by
        have hlt : B.card<F.card := by omega
        exact hlt.trans_le (Finset.card_le_card hFU)
      have hChild (C : Finset ι) (hCF : C⊆F) (hCc : C.card≤2^d)
          (hCp : C.card<U.card) :
          N (Q (finiteVectorCut C p)-finiteVectorAffine Q C p) ≤
            b+(∑ i∈C,p i)*(2*(d:ℝ)*b) := by
        let t := ∑ i∈C,p i
        have ht : 0≤t := Finset.sum_nonneg fun i _=>hp.1 i
        have ht1 : t≤1 := by
          have h₁ := Finset.sum_sdiff (f:=p) hCF
          rw [hp.2.2] at h₁
          have h₂ : 0≤∑ i∈F\C,p i := Finset.sum_nonneg fun i _=>hp.1 i
          dsimp [t]
          linarith
        rcases eq_or_lt_of_le ht with htz | htp
        · have hz := finiteVectorCut_zero hp.1 htz.symm
          rw [← finiteVectorAffine_cut Q C p,hz,hZero]
          simp [finiteVectorAffine,show (∑ i∈C,p i)=0 from htz.symm,hb,hN₀]
        · let u := t⁻¹ • finiteVectorCut C p
          have hu : finiteVectorProbability C u := finiteVectorNormalize C p hp.1 htp rfl
          have hut : t • u=finiteVectorCut C p := smul_inv_smul₀ htp.ne' _
          have hq := hScale C (hCF.trans hFU) hCp u hu t ⟨ht,ht1⟩
          have hv := ih C (hCF.trans hFU) hCc u hu
          have hAff : t • finiteVectorAffine Q C u=finiteVectorAffine Q C p := by
            rw [← finiteVectorAffine_smul,hut,finiteVectorAffine_cut]
          calc
            N (Q (finiteVectorCut C p)-finiteVectorAffine Q C p) =
                N ((Q (t • u)-t • Q u)+t • (Q u-finiteVectorAffine Q C u)) := by
                  rw [smul_sub,hut,hAff]
                  congr 1
                  abel
            _ ≤ N (Q (t • u)-t • Q u)+N (t • (Q u-finiteVectorAffine Q C u)) :=
              hNadd _ _
            _ ≤ b+t*(2*(d:ℝ)*b) := by
              rw [hNsmul t ht]
              exact add_le_add hq (mul_le_mul_of_nonneg_left hv ht)
      have hMass : (∑ i∈A,p i)+(∑ i∈B,p i)=1 := by
        rw [add_comm]
        simpa only [B,hp.2.2] using (Finset.sum_sdiff (f:=p) hAF)
      have heA := hChild A hAF hA.le hProperA
      have heB := hChild B hBF hBA hProperB
      rw [hAdd F p hp A hAF,← finiteVectorAffine_split Q (p:=p) hAF]
      change N (Q (finiteVectorCut A p)+Q (finiteVectorCut B p)-
        (finiteVectorAffine Q A p+finiteVectorAffine Q B p))≤_
      calc
        _ = N ((Q (finiteVectorCut A p)-finiteVectorAffine Q A p)+
            (Q (finiteVectorCut B p)-finiteVectorAffine Q B p)) := by congr 1; abel
        _ ≤ _ := (hNadd _ _).trans ((add_le_add heA heB).trans_eq (by
          push_cast
          rw [show b+(∑ i∈A,p i)*(2*(d:ℝ)*b)+(b+(∑ i∈B,p i)*(2*(d:ℝ)*b)) =
            2*b+((∑ i∈A,p i)+(∑ i∈B,p i))*(2*(d:ℝ)*b) by ring,hMass]
          ring))

#print axioms finiteVectorBalancedGaugeInterpolation
end BalancedBinaryForest

section ActualPatchVariation
variable {Ω S B Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace B]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairTotalVariation_add_le (u v : SignedMeasure Ω) :
    (u+v).totalVariation ≤ u.totalVariation+v.totalVariation := by
  let a := u.toJordanDecomposition.posPart+v.toJordanDecomposition.posPart
  let b := u.toJordanDecomposition.negPart+v.toJordanDecomposition.negPart
  have h : u+v = a.toSignedMeasure-b.toSignedMeasure := by
    have hu := u.toSignedMeasure_toJordanDecomposition
    have hv := v.toSignedMeasure_toJordanDecomposition
    rw [JordanDecomposition.toSignedMeasure] at hu hv
    refine (congrArg₂ (· + ·) hu.symm hv.symm).trans ?_
    dsimp [a,b]
    rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
    abel
  have hB : a+b = u.totalVariation+v.totalVariation := by
    simp only [a,b,SignedMeasure.totalVariation]
    ac_rfl
  rw [←hB,h]
  rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  exact add_le_add Measure.sub_le Measure.sub_le

theorem fairTotalVariation_smul (r : ℝ) (hr : 0≤r) (u : SignedMeasure Ω) :
    (r • u).totalVariation=r.toNNReal • u.totalVariation := by
  rw [SignedMeasure.totalVariation,SignedMeasure.toJordanDecomposition_smul_real,
    JordanDecomposition.real_smul_posPart_nonneg _ _ hr,
    JordanDecomposition.real_smul_negPart_nonneg _ _ hr]
  exact (smul_add r.toNNReal _ _).symm

theorem PositiveBandArrow.fair_map_congr {G : Y→Measure Ω} {H : Z→Measure S}
    (D : PositiveBandArrow G H) {a b : Measure Ω} [IsFiniteMeasure a] [IsFiniteMeasure b] (h : a=b) :
    D.map a=D.map b := by subst b; rfl

theorem PositiveBandArrow.fair_mono {G : Y→Measure Ω} {H : Z→Measure S}
    (D : PositiveBandArrow G H) (a b : Measure Ω) [IsFiniteMeasure a] [IsFiniteMeasure b] (h : a≤b) :
    D.map a≤D.map b := by
  have he := D.fair_map_congr (Measure.sub_add_cancel_of_le h)
  rw [D.add] at he
  rw [←he]
  exact Measure.le_add_left le_rfl

def fairDecodedVariation {G : Y→Measure Ω} {H : Z→Measure S}
    (D : PositiveBandArrow G H) (p : S→B) (u : signedGeneratedBand G) : Measure B :=
  (D.map u.val.totalVariation).map p

theorem fairDecodedVariation_finite {G : Y→Measure Ω} {H : Z→Measure S}
    (D : PositiveBandArrow G H) (p : S→B) (u : signedGeneratedBand G) :
    IsFiniteMeasure (fairDecodedVariation D p u) := by
  unfold fairDecodedVariation
  letI := D.finite u.val.totalVariation ((signedGeneratedBand_mem_iff G u.val).mp u.property)
  infer_instance

theorem fairDecodedVariation_zero {G : Y→Measure Ω} {H : Z→Measure S}
    (D : PositiveBandArrow G H) (p : S→B) :
    fairDecodedVariation D p 0=0 := by
  unfold fairDecodedVariation
  change (D.map ((0 : SignedMeasure Ω).totalVariation)).map p=0
  rw [D.fair_map_congr SignedMeasure.totalVariation_zero,D.zero,Measure.map_zero]

theorem fairDecodedVariation_add_le {G : Y→Measure Ω} {H : Z→Measure S}
    (D : PositiveBandArrow G H) {p : S→B} (hp : Measurable p) (u v : signedGeneratedBand G) :
    fairDecodedVariation D p (u+v)≤fairDecodedVariation D p u+fairDecodedVariation D p v := by
  change (D.map (u.val+v.val).totalVariation).map p≤_
  have h := D.fair_mono _ _ (fairTotalVariation_add_le u.val v.val)
  rw [D.add] at h
  exact (Measure.map_mono h hp).trans_eq (Measure.map_add _ _ hp)

theorem fairDecodedVariation_smul {G : Y→Measure Ω} {H : Z→Measure S}
    (D : PositiveBandArrow G H) {p : S→B} (hp : Measurable p) (c : ℝ) (hc : 0≤c) (u : signedGeneratedBand G) :
    fairDecodedVariation D p (c • u)=c.toNNReal • fairDecodedVariation D p u := by
  change (D.map (c • u.val).totalVariation).map p=_
  exact (congrArg (fun m : Measure S=>m.map p) ((D.fair_map_congr (fairTotalVariation_smul c hc u.val)).trans (D.smul _ _))).trans
    (Measure.map_smul c.toNNReal hp.aemeasurable)

def fairDecodedPatchGauge {G : Y→Measure Ω} {H : Z→Measure S}
    (D : PositiveBandArrow G H) (p : S→B) (W : Set B) (u : signedGeneratedBand G) : ℝ :=
  (fairDecodedVariation D p u W).toReal

theorem fairDecodedPatchGauge_add {G : Y→Measure Ω} {H : Z→Measure S}
    (D : PositiveBandArrow G H) {p : S→B} (hp : Measurable p) (W : Set B) (hW : MeasurableSet W)
    (u v : signedGeneratedBand G) :
    fairDecodedPatchGauge D p W (u+v)≤fairDecodedPatchGauge D p W u+fairDecodedPatchGauge D p W v := by
  haveI := fairDecodedVariation_finite D p u
  haveI := fairDecodedVariation_finite D p v
  unfold fairDecodedPatchGauge
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (fairDecodedVariation_add_le D hp u v W)).trans_eq
    (by rw [Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)])

theorem fairDecodedPatchGauge_scale {G : Y→Measure Ω} {H : Z→Measure S}
    (D : PositiveBandArrow G H) {p : S→B} (hp : Measurable p) (W : Set B) (c : ℝ) (hc : 0≤c) (u : signedGeneratedBand G) :
    fairDecodedPatchGauge D p W (c • u)=c*fairDecodedPatchGauge D p W u := by
  simp [fairDecodedPatchGauge,fairDecodedVariation_smul D hp c hc,Measure.smul_apply,ENNReal.toReal_mul,Real.coe_toNNReal c hc]

theorem fairDecodedPatchGauge_zero {G : Y→Measure Ω} {H : Z→Measure S}
    (D : PositiveBandArrow G H) (p : S→B) (W : Set B) :
    fairDecodedPatchGauge D p W 0=0 := by simp [fairDecodedPatchGauge,fairDecodedVariation_zero]

#print axioms fairDecodedVariation_add_le
#print axioms fairDecodedPatchGauge_scale
end ActualPatchVariation

section PatchSquareBound
set_option maxHeartbeats 1200000
variable {B Ω S Y Z : Type*} [MeasurableSpace B] [MeasurableSpace Ω] [MeasurableSpace S]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

def fairSquareRootController (μ θ : Measure B) : Measure B :=
  μ.withDensity (fun x=>ENNReal.ofReal (4*Real.sqrt (θ.rnDeriv μ x).toReal))

/-- Standard RN converts all genuine base-patch square tests into one
positive measure inequality. No pointwise Banach completion. -/
theorem fair_patch_square_controller (μ σ θ : Measure B)
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] [IsFiniteMeasure θ]
    (hσ : σ ≪ μ) (hθ : θ ≪ μ)
    (h : ∀ W,MeasurableSet W → (σ W).toReal^2≤16*(μ W).toReal*(θ W).toReal) :
    σ≤fairSquareRootController μ θ := by
  let f := fun x=>(σ.rnDeriv μ x).toReal
  let g := fun x=>(θ.rnDeriv μ x).toReal
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hg : Measurable g := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hfi : Integrable f μ := by
    simpa only [IntegrableOn,Measure.restrict_univ] using
      (Measure.integrableOn_toReal_rnDeriv (μ:=σ) (ν:=μ) (s:=univ) (measure_ne_top _ _))
  have hgi : Integrable g μ := by
    simpa only [IntegrableOn,Measure.restrict_univ] using
      (Measure.integrableOn_toReal_rnDeriv (μ:=θ) (ν:=μ) (s:=univ) (measure_ne_top _ _))
  have hLoc := threshold_squared_patch_bound_implies_ae μ 16 (by norm_num) hf hg hfi hgi
    (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg) (fun W hW=>by
      simpa only [f,g,Measure.setIntegral_toReal_rnDeriv hσ,Measure.setIntegral_toReal_rnDeriv hθ,
        measureReal_def] using h W hW)
  unfold fairSquareRootController
  rw [←Measure.withDensity_rnDeriv_eq σ μ hσ]
  apply withDensity_mono
  filter_upwards [hLoc,Measure.rnDeriv_lt_top σ μ] with x h₁ h₂
  rw [←ENNReal.ofReal_toReal h₂.ne]
  apply ENNReal.ofReal_le_ofReal
  have hr := Real.le_sqrt_of_sq_le h₁
  have hRoot : Real.sqrt 16=4 := by
    rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤16),hRoot] at hr
  exact hr


theorem fairSquareRootController_le (μ θ : Measure B) [IsFiniteMeasure μ]
    (hθ : θ≤μ) : fairSquareRootController μ θ≤(4 : ℝ≥0∞) • μ := by
  unfold fairSquareRootController
  refine (withDensity_mono (g:=fun _=> (4 : ℝ≥0∞)) ?_).trans_eq (withDensity_const _)
  filter_upwards [Measure.rnDeriv_le_one_of_le hθ] with x hx
  have hnn : (θ.rnDeriv μ x).toReal≤1 := by
    simpa using (ENNReal.toReal_mono ENNReal.one_ne_top hx)
  have hs := (Real.sqrt_le_one).mpr hnn
  rw [← ENNReal.ofReal_ofNat]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem fairDecodedPatchGauge_limit_scaling
    {G : Y→Measure Ω} {H : Z→Measure S} (D : PositiveBandArrow G H)
    (p : S→B) (μ θ : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure θ]
    (hθ : θ≤μ) (u : signedGeneratedBand G)
    (hS : fairDecodedVariation D p u ≪ μ)
    (hSquare : ∀ W,MeasurableSet W →
      ((fairDecodedVariation D p u W).toReal)^2≤16*(μ W).toReal*(θ W).toReal)
    (W : Set B) :
    fairDecodedPatchGauge D p W u≤(fairSquareRootController μ θ W).toReal := by
  let σ := fairDecodedVariation D p u
  letI : IsFiniteMeasure σ := fairDecodedVariation_finite D p u
  have hM : σ≤fairSquareRootController μ θ :=
    fair_patch_square_controller μ σ θ hS hθ.absolutelyContinuous hSquare
  have hfin : fairSquareRootController μ θ W≠∞ := by
    apply ne_top_of_le_ne_top _ (fairSquareRootController_le μ θ hθ W)
    rw [Measure.smul_apply]
    exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  exact ENNReal.toReal_mono hfin (hM W)

theorem fair_balanced_decoded_patch_bound
    {G : Y→Measure Ω} {H : Z→Measure S} (D : PositiveBandArrow G H)
    {p : S→B} (hp : Measurable p) (μ θ : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure θ]
    (hθ : θ≤μ) {ι : Type*} [DecidableEq ι] (Q : (ι→ℝ)→signedGeneratedBand G)
    (U : Finset ι) (hZero : Q 0=0)
    (hAdd : ∀ (F : Finset ι) (v : ι→ℝ),finiteVectorProbability F v →
      ∀ (A : Finset ι),A⊆F→Q v=Q (finiteVectorCut A v)+Q (finiteVectorCut (F\A) v))
    (hScaleAC : ∀ (F : Finset ι),F⊆U→F.card<U.card → ∀ (v : ι→ℝ),finiteVectorProbability F v →
      ∀ (t : ℝ),t∈Icc (0:ℝ) 1 → fairDecodedVariation D p (Q (t • v)-t • Q v) ≪ μ)
    (hScale : ∀ (F : Finset ι),F⊆U→F.card<U.card → ∀ (v : ι→ℝ),finiteVectorProbability F v →
      ∀ (t : ℝ),t∈Icc (0:ℝ) 1→∀ (W : Set B),MeasurableSet W →
        ((fairDecodedVariation D p (Q (t • v)-t • Q v) W).toReal)^2≤16*(μ W).toReal*(θ W).toReal)
    (d : ℕ) (hUd : U.card≤2^d) {v : ι→ℝ} (hv : finiteVectorProbability U v)
    {W : Set B} (hW : MeasurableSet W) :
    fairDecodedPatchGauge D p W (Q v-finiteVectorAffine Q U v)≤
      2*(d:ℝ)*(fairSquareRootController μ θ W).toReal := by
  let N : signedGeneratedBand G→ℝ := fairDecodedPatchGauge D p W
  let b : ℝ := (fairSquareRootController μ θ W).toReal
  have hScaleG : ∀ (F : Finset ι),F⊆U → F.card<U.card →
      ∀ (w : ι→ℝ),finiteVectorProbability F w → ∀ t∈Icc (0:ℝ) 1,N (Q (t • w)-t • Q w)≤b := by
    intro F hF hc w hw t ht
    let u : signedGeneratedBand G := Q (t • w)-t • Q w
    change fairDecodedPatchGauge D p W u≤(fairSquareRootController μ θ W).toReal
    exact fairDecodedPatchGauge_limit_scaling D p μ θ hθ u
      (hScaleAC F hF hc w hw t ht) (hScale F hF hc w hw t ht) W
  have hz : N 0=0 := fairDecodedPatchGauge_zero D p W
  have hA (x y : signedGeneratedBand G) : N (x+y)≤N x+N y :=
    fairDecodedPatchGauge_add D hp W hW x y
  have hS (t : ℝ) (ht : 0≤t) (u : signedGeneratedBand G) : N (t • u)=t*N u :=
    fairDecodedPatchGauge_scale D hp W t ht u
  have hb : 0≤b := ENNReal.toReal_nonneg
  change N (Q v-finiteVectorAffine Q U v)≤2*(d:ℝ)*b
  have hGeneral := @finiteVectorBalancedGaugeInterpolation ι
    (signedGeneratedBand G) ‹DecidableEq ι›
    (inferInstanceAs (AddCommGroup (signedGeneratedBand G)))
    (inferInstanceAs (Module ℝ (signedGeneratedBand G))) N hz hA hS Q U b hb hZero hAdd hScaleG d
  have hResult := hGeneral U (fun _ h=>h) hUd v hv
  exact hResult

#print axioms fair_patch_square_controller
#print axioms fair_balanced_decoded_patch_bound
end PatchSquareBound

section PatchVariationReadout
variable {Ω S B Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace B]
variable {G : Y→Measure Ω} {H : Z→Measure S}
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairDecodedVariation_difference_le (D : PositiveBandArrow G H)
    {p : S→B} (hp : Measurable p) (a b : Measure Ω) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : CountablyGeneratedAC G a) (hb : CountablyGeneratedAC G b) :
    fairDecodedVariation D p ⟨a.toSignedMeasure-b.toSignedMeasure,signed_diff_mem G a b ha hb⟩ ≤
      (D.map a).map p+(D.map b).map p := by
  have hv : (a.toSignedMeasure-b.toSignedMeasure).totalVariation≤a+b := by
    rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
      Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
    exact add_le_add Measure.sub_le Measure.sub_le
  unfold fairDecodedVariation
  have he := Measure.map_mono (D.fair_mono _ _ hv) hp
  rw [D.add,Measure.map_add _ _ hp] at he
  exact he

/-- The two Jordan parts are projected separately before their masses
are summed. This works for an intrinsic band projection, not only a
spatial restriction. -/
theorem fairDecodedVariation_patch_actual (D : PositiveBandArrow G H) {p : S→B} (hp : Measurable p)
    {W : Set B} (hW : MeasurableSet W)
    (C : (a : Measure Ω) → [IsFiniteMeasure a] → Measure Ω)
    (hFin : ∀ a [IsFiniteMeasure a],IsFiniteMeasure (C a))
    (hSub : ∀ a b [IsFiniteMeasure a] [IsFiniteMeasure b],C (a-b)=C a-C b)
    (hRead : ∀ a [IsFiniteMeasure a],CountablyGeneratedAC G a → D.map a (p ⁻¹' W)=C a univ)
    (a b : Measure Ω) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : CountablyGeneratedAC G a) (hb : CountablyGeneratedAC G b) :
    fairDecodedVariation D p ⟨a.toSignedMeasure-b.toSignedMeasure,signed_diff_mem G a b ha hb⟩ W =
      ((@Measure.toSignedMeasure _ _ (C a) (hFin a))-
       (@Measure.toSignedMeasure _ _ (C b) (hFin b))).totalVariation univ := by
  letI := hFin a
  letI := hFin b
  have hV : (a.toSignedMeasure-b.toSignedMeasure).totalVariation=(a-b)+(b-a) := by
    rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
      Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  have hV' : ((C a).toSignedMeasure-(C b).toSignedMeasure).totalVariation=(C a-C b)+(C b-C a) := by
    rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
      Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  unfold fairDecodedVariation
  change ((D.map (a.toSignedMeasure-b.toSignedMeasure).totalVariation).map p) W=_
  rw [Measure.map_apply hp hW,D.fair_map_congr hV,D.add,Measure.add_apply,
    hRead (a-b) (ha.mono Measure.sub_le),hRead (b-a) (hb.mono Measure.sub_le),hSub,hSub,hV',Measure.add_apply]

#print axioms fairDecodedVariation_patch_actual
end PatchVariationReadout

section FairProperNominalProbes
variable {S B Y : Type*} [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]
set_option maxHeartbeats 550000

/-- Every normalized partial row is the actual cut of a member
of the whole lift slice; the completion is legal with arbitrary base. -/
theorem PartialAvailableRow.exists_full_original_cut
    (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {X : Set B} (hX : MeasurableSet X)
    {r : Measure S} (hr : PartialAvailableRow P p μ X r) :
    ∃ y,(P y).restrict (p ⁻¹' X)=r := by
  let y₀ : Y := Classical.choice ‹Nonempty Y›
  let f := (P y₀).restrict (p ⁻¹' Xᶜ)
  have hFm : f.map p=μ.restrict Xᶜ := by rw [←Measure.restrict_map hp hX.compl,hP]
  have hRmap : (r+f).map p=μ := by
    rw [Measure.map_add _ _ hp,hr.2,hFm,Measure.restrict_add_restrict_compl hX]
  have hRG : CountablyGeneratedAC P (r+f) :=
    hr.1.add ((CountablyGeneratedAC.generator P y₀).mono Measure.restrict_le_self)
  letI : IsFiniteMeasure r := measure_solidHull_finite hp (hr.2.le.trans Measure.restrict_le_self)
  letI : IsFiniteMeasure f := inferInstanceAs (IsFiniteMeasure ((P y₀).restrict (p ⁻¹' Xᶜ)))
  obtain ⟨y,hy⟩ := hFull _ hRG hRmap
  use y
  rw [hy,Measure.restrict_add]
  have hR0 : r (p ⁻¹' X)ᶜ=0 := by
    rw [←preimage_compl,←Measure.map_apply hp hX.compl,hr.2,Measure.restrict_apply hX.compl,
      compl_inter_self,measure_empty]
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hR0)]
  have hz : f.restrict (p ⁻¹' X)=0 := by
    change ((P y₀).restrict (p ⁻¹' Xᶜ)).restrict (p ⁻¹' X)=0
    rw [Measure.restrict_restrict (hp hX),←preimage_inter,inter_compl_self,preimage_empty,Measure.restrict_empty]
  rw [hz,add_zero]

/-- The arbitrary-base proper-support scaling probe is an actual offered
pair, not hypothetical observation laws. -/
theorem fairProperNominalProbes (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {X : Set B} (hX : MeasurableSet X)
    {a d : Measure S} (ha : PartialAvailableRow P p μ X a)
    (hd : PartialAvailableRow P p μ X d) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    ∃ i j, ∀ W⊆X,MeasurableSet W →
      (P i).restrict (p ⁻¹' W)=ENNReal.ofReal t • a.restrict (p ⁻¹' W)+
        ENNReal.ofReal (1-t) • d.restrict (p ⁻¹' W) ∧
      (P j).restrict (p ⁻¹' W)=a.restrict (p ⁻¹' W) := by
  let u := ENNReal.ofReal t • a+ENNReal.ofReal (1-t) • d
  have hu : PartialAvailableRow P p μ X u := by
    refine ⟨(ha.1.smul _).add (hd.1.smul _),?_⟩
    unfold u
    rw [Measure.map_add _ _ hp,Measure.map_smul _ hp.aemeasurable,Measure.map_smul _ hp.aemeasurable,
      ha.2,hd.2,←add_smul,←ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]
    have ht' : t+(1-t)=1 := by ring
    rw [ht',ENNReal.ofReal_one,one_smul]
  obtain ⟨i,hi⟩ := hu.exists_full_original_cut hp hP hFull hX
  obtain ⟨j,hj⟩ := ha.exists_full_original_cut hp hP hFull hX
  refine ⟨i,j,fun W hWX hW=>?_⟩
  have he (r : Measure S) : (r.restrict (p ⁻¹' X)).restrict (p ⁻¹' W)=r.restrict (p ⁻¹' W) := by
    rw [Measure.restrict_restrict (hp hW),inter_eq_left.mpr (preimage_mono hWX)]
  rw [←he (P i),←he (P j),hi,hj]
  unfold u
  rw [Measure.restrict_add,Measure.restrict_smul,Measure.restrict_smul]
  exact ⟨rfl,rfl⟩
#print axioms fairProperNominalProbes
end FairProperNominalProbes

section FairProperScalingActual
universe us ub uy uo
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairENNRealScale_le (t : ℝ) (ht : t≤1) (r : Measure S) :
    ENNReal.ofReal t • r≤r := by
  intro C
  rw [Measure.smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_left bot_le (by simpa using ENNReal.ofReal_le_ofReal ht)

/-- A genuine partially encoded probability vector and a genuinely
disjoint spare row give the full proper-support variance estimate. -/
theorem fairProperScaling_patch (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {X : Set B} (hX : MeasurableSet X)
    {a d : Measure S} (ha : PartialAvailableRow P p μ X a)
    (hd : PartialAvailableRow P p μ X d) (hDis : a ⟂ₘ d)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1)
    (E : Measure S→Measure Ω)
    (hFin : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hMass : ∀ u,InMeasureSolidHull P p μ u→E u univ=u univ)
    (hDisAdd : ∀ u v,InMeasureSolidHull P p μ (u+v)→u ⟂ₘ v→E (u+v)=E u+E v)
    (hDisImage : ∀ u v,InMeasureSolidHull P p μ u→InMeasureSolidHull P p μ v→u ⟂ₘ v→E u ⟂ₘ E v)
    (θ : Measure B) [IsFiniteMeasure θ]
    (hGain : ∀ i j W,MeasurableSet W →
      let a := (P i).restrict (p ⁻¹' W)
      let b := (P j).restrict (p ⁻¹' W)
      letI := hFin a ((show InMeasureSolidHull P p μ (P i) from
        ⟨CountablyGeneratedAC.generator P i,(hP i).le⟩).downward hp Measure.restrict_le_self)
      letI := hFin b ((show InMeasureSolidHull P p μ (P j) from
        ⟨CountablyGeneratedAC.generator P j,(hP j).le⟩).downward hp Measure.restrict_le_self)
      fairBinaryRisk a b-fairBinaryRisk (E a) (E b)≤(θ W).toReal)
    {W : Set B} (hWX : W⊆X) (hW : MeasurableSet W) :
    let b := a.restrict (p ⁻¹' W)
    let aa := ENNReal.ofReal t • b
    let hB : InMeasureSolidHull P p μ b :=
      (show InMeasureSolidHull P p μ a from ⟨ha.1,ha.2.le.trans Measure.restrict_le_self⟩).downward hp Measure.restrict_le_self
    let hA : InMeasureSolidHull P p μ aa := hB.downward hp (fairENNRealScale_le t ht.2 b)
    letI := hFin b hB
    letI := hFin aa hA
    (((E aa).toSignedMeasure-t • (E b).toSignedMeasure).totalVariation univ).toReal^2≤
      16*(μ W).toReal*(θ W).toReal := by
  dsimp only
  obtain ⟨i,j,hr⟩ := fairProperNominalProbes hp hP hFull hX ha hd t ht
  obtain ⟨hi,hj⟩ := hr W hWX hW
  let W' := p ⁻¹' W
  let b := a.restrict W'
  let aa : Measure S := ENNReal.ofReal t • b
  let r : Measure S := ENNReal.ofReal (1-t) • d.restrict W'
  letI : IsFiniteMeasure a := measure_solidHull_finite hp (ha.2.le.trans Measure.restrict_le_self)
  letI : IsFiniteMeasure d := measure_solidHull_finite hp (hd.2.le.trans Measure.restrict_le_self)
  letI : IsFiniteMeasure b := inferInstanceAs (IsFiniteMeasure (a.restrict W'))
  have hFullHull (y : Y) : InMeasureSolidHull P p μ (P y) :=
    ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩
  have hSum : InMeasureSolidHull P p μ (aa+r) := by
    exact hi ▸ (hFullHull i).downward hp Measure.restrict_le_self
  have hA : InMeasureSolidHull P p μ aa := hSum.downward hp (Measure.le_add_right le_rfl)
  have hR : InMeasureSolidHull P p μ r := hSum.downward hp (Measure.le_add_left le_rfl)
  have hB : InMeasureSolidHull P p μ b :=
    (show InMeasureSolidHull P p μ a from ⟨ha.1,ha.2.le.trans Measure.restrict_le_self⟩).downward hp Measure.restrict_le_self
  letI : IsFiniteMeasure aa := measure_solidHull_finite hp hA.2
  letI : IsFiniteMeasure r := measure_solidHull_finite hp hR.2
  letI : IsFiniteMeasure (E aa) := hFin _ hA
  letI : IsFiniteMeasure (E b) := hFin _ hB
  letI : IsFiniteMeasure (E r) := hFin _ hR
  have hbb : b ⟂ₘ r := hDis.mono_ac Measure.restrict_le_self.absolutelyContinuous
    (Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous)
  have hss : aa ⟂ₘ r := hbb.mono_ac Measure.smul_absolutelyContinuous (Measure.AbsolutelyContinuous.refl _)
  have hS : (aa+b) ⟂ₘ r := hss.add_left hbb
  have hHS : (E aa+E b) ⟂ₘ E r := (hDisImage aa r hA hR hss).add_left (hDisImage b r hB hR hbb)
  have hmassA : E aa univ=ENNReal.ofReal t*b univ := by
    rw [hMass _ hA, show aa=ENNReal.ofReal t • b from rfl,Measure.smul_apply,smul_eq_mul]
  have hμW : b univ=μ W := by
    change (a.restrict (p ⁻¹' W)) univ=μ W
    rw [Measure.restrict_apply_univ,←Measure.map_apply hp hW,ha.2,
      Measure.restrict_apply hW,inter_eq_left.mpr hWX]
  have hG := hGain i j W hW
  have hGi : fairBinaryRisk (aa+r) b-fairBinaryRisk (E aa+E r) (E b)≤(θ W).toReal := by
    change fairBinaryRisk ((P i).restrict W') ((P j).restrict W')-
      fairBinaryRisk (E ((P i).restrict W')) (E ((P j).restrict W'))≤_ at hG
    rwa [show (P i).restrict W'=aa+r from hi,show (P j).restrict W'=b from hj,hDisAdd _ _ hSum hss] at hG
  have hQ := fairBinaryRisk_proper_label_scaling b r (E aa) (E b) (E r) t ht hmassA (hMass _ hB) hS hHS
  change (((E aa).toSignedMeasure-t • (E b).toSignedMeasure).totalVariation univ).toReal^2≤_
  have hWn : 0≤(μ W).toReal := ENNReal.toReal_nonneg
  have hTn : 0≤(θ W).toReal := ENNReal.toReal_nonneg
  have hC : 0≤2*(1+t)^3*(μ W).toReal :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith [ht.1]) _)) hWn
  rw [hμW] at hQ
  refine hQ.trans ((mul_le_mul_of_nonneg_left hGi hC).trans ?_)
  have hN : 2*(1+t)^3≤16 := by
    have hh1 : 0≤1+t := by linarith [ht.1]
    have hh2 : 1+t≤2 := by linarith [ht.2]
    have htN := pow_le_pow_left₀ hh1 hh2 3
    nlinarith
  calc
    _ = (2*(1+t)^3)*((μ W).toReal*(θ W).toReal) := by ring
    _ ≤ 16*((μ W).toReal*(θ W).toReal) := mul_le_mul_of_nonneg_right hN (mul_nonneg hWn hTn)
    _ = _ := by ring

#print axioms fairProperScaling_patch
end FairProperScalingActual

section PhysicalGainReadoutAdapter
universe us ub uy uo
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 600000
set_option linter.style.haveILetI false

theorem fairGlobalGainBudget_actual_cut (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (L : Y→Y→Measure B) (E : Measure S→Measure Ω)
    (hFin : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hLe : ∀ i j,L i j≤sourceFairProbeLoss P p i j)
    (hExact : ∀ i j W,MeasurableSet W →
      let a := (P i).restrict (p ⁻¹' W)
      let b := (P j).restrict (p ⁻¹' W)
      letI := hFin a ((show InMeasureSolidHull P p μ (P i) from
        ⟨CountablyGeneratedAC.generator P i,(hP i).le⟩).downward hp Measure.restrict_le_self)
      letI := hFin b ((show InMeasureSolidHull P p μ (P j) from
        ⟨CountablyGeneratedAC.generator P j,(hP j).le⟩).downward hp Measure.restrict_le_self)
      (L i j W).toReal=fairBinaryRisk (E a) (E b))
    (θ : Measure B) [IsFiniteMeasure θ]
    (hθ : ∀ i j,sourceFairProbeLoss P p i j-L i j≤θ) :
    ∀ i j W,MeasurableSet W →
      let a := (P i).restrict (p ⁻¹' W)
      let b := (P j).restrict (p ⁻¹' W)
      letI := hFin a ((show InMeasureSolidHull P p μ (P i) from
        ⟨CountablyGeneratedAC.generator P i,(hP i).le⟩).downward hp Measure.restrict_le_self)
      letI := hFin b ((show InMeasureSolidHull P p μ (P j) from
        ⟨CountablyGeneratedAC.generator P j,(hP j).le⟩).downward hp Measure.restrict_le_self)
      fairBinaryRisk a b-fairBinaryRisk (E a) (E b)≤(θ W).toReal := by
  intro i j W hW
  letI : IsFiniteMeasure (L i j) := isFiniteMeasure_of_le _ (hLe i j)
  have h := ENNReal.toReal_mono (measure_ne_top θ W) (hθ i j W)
  rw [Measure.sub_apply hW (hLe i j),ENNReal.toReal_sub_of_le (hLe i j W)
    (measure_ne_top _ _),sourceFairProbeLoss_cut hp i j hW,hExact i j W hW] at h
  exact h

#print axioms fairGlobalGainBudget_actual_cut
end PhysicalGainReadoutAdapter

section ActualProperDecodingScale
universe us ub uy uo
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω} [∀ y,IsFiniteMeasure (P y)]
variable [∀ y,IsFiniteMeasure (T y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 650000
set_option linter.style.haveILetI false

theorem fairNonlinear_singular_from_inf (E : Measure S→Measure Ω) (hZero : E 0=0)
    (hInf : ∀ u v,InMeasureSolidHull P p μ u→InMeasureSolidHull P p μ v→E (u⊓v)=E u⊓E v)
    (u v : Measure S) (hu : InMeasureSolidHull P p μ u) (hv : InMeasureSolidHull P p μ v)
    (h : u ⟂ₘ v) :
    E u ⟂ₘ E v := by
  apply Measure.mutuallySingular_iff_disjoint.mpr
  apply disjoint_iff.mpr
  rw [←hInf u v hu hv,show u⊓v=0 from disjoint_iff.mp (Measure.mutuallySingular_iff_disjoint.mp h),hZero]
  rfl

def fairEncodedSignedLaw (T : Y→Measure Ω) (E : Measure S→Measure Ω)
    (u : Measure S) (hF : IsFiniteMeasure (E u)) (hU : CountablyGeneratedAC T (E u)) :
    signedGeneratedBand T :=
  ⟨@Measure.toSignedMeasure _ _ (E u) hF,signed_toSignedMeasure_mem T _ hU⟩

theorem fairUnmarkedActualProperScale (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    {D : PositiveBandArrow T P} {A : PartialRowRepresentation P T p} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp μ T D.map D.toSignedLinear E)
    (θ : Measure B) [IsFiniteMeasure θ]
    (hθ : ∀ i j,sourceFairProbeLoss P p i j-unmarkedFairProbeLoss hp D hD i j≤θ)
    {X : Set B} (hX : MeasurableSet X) {a d : Measure S}
    (ha : PartialAvailableRow P p μ X a) (hd : PartialAvailableRow P p μ X d) (hDis : a ⟂ₘ d)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    let hHull : InMeasureSolidHull P p μ a := ⟨ha.1,ha.2.le.trans Measure.restrict_le_self⟩
    let tA := ENNReal.ofReal t • a
    let htA : InMeasureSolidHull P p μ tA := hHull.downward hp (fairENNRealScale_le t ht.2 a)
    let u := fairEncodedSignedLaw T E tA (hE.finite _ htA) (hE.image _ htA)
    let v := fairEncodedSignedLaw T E a (hE.finite _ hHull) (hE.image _ hHull)
    let σ := fairDecodedVariation D p (u-t • v)
    ∀ W⊆X,MeasurableSet W → (σ W).toReal^2≤16*(μ W).toReal*(θ W).toReal := by
  dsimp only
  intro W hWX hW
  have hHull : InMeasureSolidHull P p μ a := ⟨ha.1,ha.2.le.trans Measure.restrict_le_self⟩
  let tA : Measure S := ENNReal.ofReal t • a
  have htA : InMeasureSolidHull P p μ tA := hHull.downward hp (fairENNRealScale_le t ht.2 a)
  letI : IsFiniteMeasure (E a) := hE.finite _ hHull
  letI : IsFiniteMeasure (E tA) := hE.finite _ htA
  have hE0 : E 0=0 := Measure.measure_univ_eq_zero.mp (hE.mass 0 solidHull_zero)
  have hLocal := fairGlobalGainBudget_actual_cut hp hP (unmarkedFairProbeLoss hp D hD) E hE.finite
    (unmarkedFairProbeLoss_source_le hp hP hD hA hE)
    (fun i j W hW=>unmarkedFairProbeLoss_exact hp hP hD hA hE i j hW) θ hθ
  have hScale := fairProperScaling_patch hp hP hFull hX ha hd hDis t ht E hE.finite hE.mass
    (fun u v h hDij=>unmarked_nonlinear_disjoint_add hp hE h hDij)
    (fairNonlinear_singular_from_inf E hE0 hE.inf) θ hLocal hWX hW
  have hV := unmarked_fairBinaryVariation_actualReadout hp hD hA hE htA hHull (hp hW) t
  change ((D.map ((E tA).toSignedMeasure-t • (E a).toSignedMeasure).totalVariation).map p W).toReal^2≤_
  rw [Measure.map_apply hp hW,hV]
  simpa only [tA,Measure.restrict_smul] using hScale

#print axioms fairUnmarkedActualProperScale
theorem fairMarkedActualProperScale (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {D : PositiveBandArrow T P} {E}
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D.map)
    (hE : MarkedGlobalNonlinearSpec P T p q μ D.map E)
    (θ : Measure B) [IsFiniteMeasure θ]
    (hθ : ∀ i j,sourceFairProbeLoss P p i j-markedFairProbeLoss T q i j≤θ)
    {X : Set B} (hX : MeasurableSet X) {a d : Measure S}
    (ha : PartialAvailableRow P p μ X a) (hd : PartialAvailableRow P p μ X d) (hDis : a ⟂ₘ d)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    let hHull : InMeasureSolidHull P p μ a := ⟨ha.1,ha.2.le.trans Measure.restrict_le_self⟩
    let tA := ENNReal.ofReal t • a
    let htA : InMeasureSolidHull P p μ tA := hHull.downward hp (fairENNRealScale_le t ht.2 a)
    let u := fairEncodedSignedLaw T E tA (hE.finite _ htA) (hE.mem _ htA)
    let v := fairEncodedSignedLaw T E a (hE.finite _ hHull) (hE.mem _ hHull)
    let σ := fairDecodedVariation D p (u-t • v)
    ∀ W⊆X,MeasurableSet W → (σ W).toReal^2≤16*(μ W).toReal*(θ W).toReal := by
  dsimp only
  intro W hWX hW
  have hHull : InMeasureSolidHull P p μ a := ⟨ha.1,ha.2.le.trans Measure.restrict_le_self⟩
  let tA : Measure S := ENNReal.ofReal t • a
  have htA : InMeasureSolidHull P p μ tA := hHull.downward hp (fairENNRealScale_le t ht.2 a)
  letI : IsFiniteMeasure (E a) := hE.finite _ hHull
  letI : IsFiniteMeasure (E tA) := hE.finite _ htA
  have hMass (u : Measure S) (hu : InMeasureSolidHull P p μ u) : E u univ=u univ := by
    simpa only [Measure.map_apply hp MeasurableSet.univ,Measure.map_apply hq MeasurableSet.univ,
      preimage_univ] using congrArg (fun σ : Measure B=>σ univ) (hE.base u hu)
  have hE0 : E 0=0 := Measure.measure_univ_eq_zero.mp (hMass 0 solidHull_zero)
  have hLocal := fairGlobalGainBudget_actual_cut hp hP (markedFairProbeLoss T q) E hE.finite
    (markedFairProbeLoss_source_le hp hq hP hD hE)
    (fun i j W hW=>markedFairProbeLoss_exact hp hq hP hE i j hW) θ hθ
  have hScale := fairProperScaling_patch hp hP hFull hX ha hd hDis t ht E hE.finite hMass
    (fun u v h hDij=>marked_nonlinear_disjoint_add hp hq hE h hDij)
    (fairNonlinear_singular_from_inf E hE0 hE.inf) θ hLocal hWX hW
  let z := fairEncodedSignedLaw T E tA (hE.finite _ htA) (hE.mem _ htA)-
    t • fairEncodedSignedLaw T E a (hE.finite _ hHull) (hE.mem _ hHull)
  have hGen := (signedGeneratedBand_mem_iff T z.val).mp z.property
  have hMap := hD.base z.val.totalVariation hGen
  have hV := marked_fairBinaryVariation_actualReadout hp hq hE htA hHull hW t
  change ((D.map z.val.totalVariation).map p W).toReal^2≤_
  rw [hMap]
  change ((((E tA).toSignedMeasure-t • (E a).toSignedMeasure).totalVariation.map q) W).toReal^2≤_
  rw [hV]
  simpa only [tA,Measure.restrict_smul] using hScale

#print axioms fairMarkedActualProperScale

end ActualProperDecodingScale

section FairFiniteRowLaws
variable {S B Y I : Type*} [MeasurableSpace S] [MeasurableSpace B] [Fintype I]
variable {P : Y→Measure S} {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]
set_option maxHeartbeats 500000

def fairFiniteRowLaw (γ : I→Measure S) (v : I→ℝ) : Measure S :=
  ∑ i,ENNReal.ofReal (v i) • γ i

theorem fairFiniteRowLaw_marginal (hp : Measurable p) {X : Set B}
    {γ : I→Measure S} (hγ : ∀ i,(γ i).map p=μ.restrict X)
    (v : I→ℝ) (hv : ∀ i,0≤v i) :
    (fairFiniteRowLaw γ v).map p=ENNReal.ofReal (∑ i,v i) • μ.restrict X := by
  unfold fairFiniteRowLaw
  have h (F : Finset I) :
      (∑ i∈F,ENNReal.ofReal (v i) • γ i).map p=ENNReal.ofReal (∑ i∈F,v i) • μ.restrict X := by
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,Measure.map_add _ _ hp,ih,
        Measure.map_smul _ hp.aemeasurable,hγ,ENNReal.ofReal_add (hv i) (Finset.sum_nonneg (fun i _=>hv i)),add_smul]
  exact h _

theorem fairFiniteRowLaw_generated {γ : I→Measure S} (hγ : ∀ i,CountablyGeneratedAC P (γ i)) (v : I→ℝ) :
    CountablyGeneratedAC P (fairFiniteRowLaw γ v) := by
  classical
  unfold fairFiniteRowLaw
  have hF (F : Finset I) : CountablyGeneratedAC P (∑ i∈F,ENNReal.ofReal (v i) • γ i) := by
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using CountablyGeneratedAC.zero P
    | @insert i F hi ih =>
      rw [Finset.sum_insert hi]
      exact ((hγ i).smul _).add ih
  exact hF _

theorem fairFiniteRowLaw_solid (hp : Measurable p) {X : Set B}
    {γ : I→Measure S} (hγ : ∀ i,PartialAvailableRow P p μ X (γ i))
    (v : I→ℝ) (hv : ∀ i,0≤v i) (hs : ∑ i,v i≤1) :
    InMeasureSolidHull P p μ (fairFiniteRowLaw γ v) := by
  refine ⟨fairFiniteRowLaw_generated (fun i=>(hγ i).1) v,?_⟩
  rw [fairFiniteRowLaw_marginal hp (fun i=>(hγ i).2) v hv]
  intro C
  rw [Measure.smul_apply,smul_eq_mul]
  have hC : ENNReal.ofReal (∑ i,v i)≤1 := by simpa using ENNReal.ofReal_le_ofReal hs
  exact (mul_le_of_le_one_left bot_le hC).trans (Measure.restrict_le_self C)

theorem fairFiniteRowLaw_partial (hp : Measurable p) {X : Set B}
    {γ : I→Measure S} (hγ : ∀ i,PartialAvailableRow P p μ X (γ i))
    (v : I→ℝ) (hv : ∀ i,0≤v i) (hs : ∑ i,v i=1) :
    PartialAvailableRow P p μ X (fairFiniteRowLaw γ v) := by
  refine ⟨fairFiniteRowLaw_generated (fun i=>(hγ i).1) v,?_⟩
  rw [fairFiniteRowLaw_marginal hp (fun i=>(hγ i).2) v hv,hs,ENNReal.ofReal_one,one_smul]

theorem fairFiniteRowLaw_smul (γ : I→Measure S) (v : I→ℝ)
    (t : ℝ) (ht : 0≤t) :
    fairFiniteRowLaw γ (t • v)=ENNReal.ofReal t • fairFiniteRowLaw γ v := by
  unfold fairFiniteRowLaw
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_mul ht,mul_smul]

theorem fairFiniteRowLaw_supported {γ : I→Measure S} {C : I→Set S}
    (hγ : ∀ i,γ i (C i)ᶜ=0) (F : Finset I) (v : I→ℝ) (hv : ∀ i∉F,v i=0) :
    (fairFiniteRowLaw γ v) (⋃ i : F,C i.1)ᶜ=0 := by
  unfold fairFiniteRowLaw
  rw [Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i∈F
  · have hi' : (⋃ i : F,C i.1)ᶜ⊆(C i)ᶜ :=
      compl_subset_compl.mpr (subset_iUnion (fun j : F=>C j.1) ⟨i,hi⟩)
    rw [Measure.smul_apply,measure_mono_null hi' (hγ i),smul_zero]
  · simp [hv i hi]

theorem fairFiniteRowLaw_mutualSingular {γ : I→Measure S} {C : I→Set S}
    (hC : ∀ i,MeasurableSet (C i)) (hγ : ∀ i,γ i (C i)ᶜ=0)
    (hD : Pairwise (Disjoint on C))
    (F G : Finset I) (hFG : Disjoint F G) (v w : I→ℝ)
    (hv : ∀ i∉F,v i=0) (hw : ∀ i∉G,w i=0) :
    fairFiniteRowLaw γ v ⟂ₘ fairFiniteRowLaw γ w := by
  let A := ⋃ i : F,C i.1
  let B := ⋃ i : G,C i.1
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have hne : i.val≠j.val := fun h=>Finset.disjoint_left.mp hFG i.property (h.symm ▸ j.property)
    exact Set.disjoint_left.mp (hD hne) hi hj
  exact ⟨Aᶜ,(MeasurableSet.iUnion (fun i : F=>hC i.1)).compl,
    fairFiniteRowLaw_supported hγ F v hv,by
      rw [compl_compl]
      exact measure_mono_null (disjoint_left.mp hAB) (fairFiniteRowLaw_supported hγ G w hw)⟩

#print axioms fairFiniteRowLaw_solid
#print axioms fairFiniteRowLaw_mutualSingular
end FairFiniteRowLaws

section FairDecodedScaledVariation
variable {S B Ω Y Z : Type*} [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {G : Y→Measure Ω} {H : Z→Measure S}
set_option maxHeartbeats 520000
set_option linter.style.haveILetI false

theorem fairDecodedVariation_scaled_diff_le (D : PositiveBandArrow G H)
    {p : S→B} (hp : Measurable p) (a b : Measure Ω) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : CountablyGeneratedAC G a) (hb : CountablyGeneratedAC G b)
    (t : ℝ) (ht : 0≤t) :
    fairDecodedVariation D p
      ((⟨a.toSignedMeasure,signed_toSignedMeasure_mem G a ha⟩ : signedGeneratedBand G) -
        t • (⟨b.toSignedMeasure,signed_toSignedMeasure_mem G b hb⟩ : signedGeneratedBand G))
    ≤ (D.map a).map p+t.toNNReal • (D.map b).map p := by
  have ht' : t • b.toSignedMeasure=(t.toNNReal • b).toSignedMeasure := by
    rw [Measure.toSignedMeasure_smul]
    change t • b.toSignedMeasure=(t.toNNReal:ℝ) • b.toSignedMeasure
    rw [Real.coe_toNNReal t ht]
  let z : signedGeneratedBand G :=
    (⟨a.toSignedMeasure,signed_toSignedMeasure_mem G a ha⟩ : signedGeneratedBand G) -
      t • (⟨b.toSignedMeasure,signed_toSignedMeasure_mem G b hb⟩ : signedGeneratedBand G)
  let z' : signedGeneratedBand G :=
    ⟨a.toSignedMeasure-(t.toNNReal • b).toSignedMeasure,signed_diff_mem G _ _ ha (hb.smul _)⟩
  have he : z=z' := Subtype.ext (congrArg (a.toSignedMeasure-·) ht')
  have h := fairDecodedVariation_difference_le D hp a (t.toNNReal • b) ha (hb.smul _)
  change fairDecodedVariation D p z ≤ _
  rw [he]
  exact h.trans_eq (by rw [D.smul,Measure.map_smul _ hp.aemeasurable])

theorem fairGauge_patch_inside_of_AC {σ μ : Measure B} {X W : Set B}
    (hW : MeasurableSet W) (hX : MeasurableSet X) (h : σ ≪ μ.restrict X) :
    σ W=σ (W∩X) := by
  have hz : σ Xᶜ=0 := h (by rw [Measure.restrict_apply hX.compl,compl_inter_self,measure_empty])
  have he : σ.restrict X=σ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hz)
  rw [←Measure.restrict_apply hW,he]

#print axioms fairDecodedVariation_scaled_diff_le
end FairDecodedScaledVariation

section FairFiniteRankUniform
universe us ub uy uo ui
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo} {I : Type ui}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
variable {P : Y→Measure S} {T : Y→Measure Ω} [∀ y,IsFiniteMeasure (P y)]
variable [∀ y,IsFiniteMeasure (T y)]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 720000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

def fairRankQ (P : Y→Measure S) (T : Y→Measure Ω) (p : S→B) (μ : Measure B) (E : Measure S→Measure Ω)
    (hFin : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hImg : ∀ u,InMeasureSolidHull P p μ u→CountablyGeneratedAC T (E u))
    (γ : I→Measure S) (v : I→ℝ) : signedGeneratedBand T := by
  classical
  exact if h : InMeasureSolidHull P p μ (fairFiniteRowLaw γ v) then
    fairEncodedSignedLaw T E _ (hFin _ h) (hImg _ h) else 0

theorem fairRankQ_onHull (E : Measure S→Measure Ω)
    (hFin : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hImg : ∀ u,InMeasureSolidHull P p μ u→CountablyGeneratedAC T (E u))
    {γ : I→Measure S} {v : I→ℝ} (h : InMeasureSolidHull P p μ (fairFiniteRowLaw γ v)) :
    fairRankQ P T p μ E hFin hImg γ v=
      fairEncodedSignedLaw T E _ (hFin _ h) (hImg _ h) := by
  simp [fairRankQ,h]

theorem fairRankQ_of_law_eq (E : Measure S→Measure Ω)
    (hFin : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hImg : ∀ u,InMeasureSolidHull P p μ u→CountablyGeneratedAC T (E u))
    {γ : I→Measure S} {v : I→ℝ} {u : Measure S}
    (h : InMeasureSolidHull P p μ u) (he : fairFiniteRowLaw γ v=u) :
    fairRankQ P T p μ E hFin hImg γ v=
      fairEncodedSignedLaw T E _ (hFin _ h) (hImg _ h) := by
  subst u
  exact fairRankQ_onHull E hFin hImg h

theorem fairFiniteRowLaw_unit (γ : I→Measure S) (j : I) :
    fairFiniteRowLaw γ (finiteVectorUnit j)=γ j := by
  unfold fairFiniteRowLaw
  rw [Finset.sum_eq_single j]
  · simp [finiteVectorUnit,finiteVectorCut]
  · intro b _ h
    simp [finiteVectorUnit,finiteVectorCut,h]
  · simp

theorem fairFiniteRowLaw_cut_add (γ : I→Measure S) {F A : Finset I} (hAF : A⊆F)
    {v : I→ℝ} (hv : finiteVectorProbability F v) :
    fairFiniteRowLaw γ v =
      fairFiniteRowLaw γ (finiteVectorCut A v)+fairFiniteRowLaw γ (finiteVectorCut (F\A) v) := by
  unfold fairFiniteRowLaw
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈A
  · have hz : i∉F\A := fun hh=>(Finset.mem_sdiff.mp hh).2 hi
    simp [finiteVectorCut,hi,hz]
  · by_cases hiF : i∈F
    · have hz := Finset.mem_sdiff.mpr ⟨hiF,hi⟩
      simp [finiteVectorCut,hi,hz]
    · have hz : i∉F\A := fun hh=>hiF (Finset.mem_sdiff.mp hh).1
      simp [finiteVectorCut,hi,hz,hv.2.1 i hiF]

theorem fairFiniteRowLaw_sum_full {F : Finset I} {v : I→ℝ} (hv : finiteVectorProbability F v) :
    ∑ i,v i=1 := by
  rw [← Finset.sum_subset (Finset.subset_univ F) (fun i _ hi=>hv.2.1 i hi),hv.2.2]

theorem fairFiniteRankUniformPatchUpper (hp : Measurable p)
    {D : PositiveBandArrow T P} {E : Measure S→Measure Ω}
    (hFin : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hImg : ∀ u,InMeasureSolidHull P p μ u→CountablyGeneratedAC T (E u))
    (hRec : ∀ u (hu : InMeasureSolidHull P p μ u),@D.map (E u) (hFin _ hu)=u)
    (hZero : E 0=0)
    (hDisAdd : ∀ u v,InMeasureSolidHull P p μ (u+v)→u ⟂ₘ v→E (u+v)=E u+E v)
    (θ : Measure B) [IsFiniteMeasure θ] (hθ : θ≤μ)
    {X : Set B} (hX : MeasurableSet X)
    (hProper : ∀ a d : Measure S, ∀ ha : PartialAvailableRow P p μ X a,
      PartialAvailableRow P p μ X d→a ⟂ₘ d→∀ (t : ℝ) (ht : t∈Icc (0:ℝ) 1),
      let hHull : InMeasureSolidHull P p μ a := ⟨ha.1,ha.2.le.trans Measure.restrict_le_self⟩
      let tA := ENNReal.ofReal t • a
      let htA := hHull.downward hp (fairENNRealScale_le t ht.2 a)
      let u := fairEncodedSignedLaw T E tA (hFin _ htA) (hImg _ htA)
      let v := fairEncodedSignedLaw T E a (hFin _ hHull) (hImg _ hHull)
      let σ := fairDecodedVariation D p (u-t • v)
      ∀ W⊆X,MeasurableSet W → (σ W).toReal^2≤16*(μ W).toReal*(θ W).toReal)
    (C : I→Set S) (γ : I→Measure S) (hC : ∀ i,MeasurableSet (C i))
    (hD : Pairwise (Disjoint on C)) (hγ : ∀ i,SupportedBaseRow P p μ X (C i) (γ i))
    (n : ℕ) (hn : Fintype.card I≤2^n)
    (v : I→ℝ) (hv : finiteVectorProbability Finset.univ v)
    {W : Set B} (hW : MeasurableSet W) :
    let Q := fairRankQ P T p μ E hFin hImg γ
    fairDecodedPatchGauge D p W (Q v-finiteVectorAffine Q Finset.univ v)≤
      2*(n:ℝ)*(fairSquareRootController μ θ W).toReal := by
  classical
  let Q := fairRankQ P T p μ E hFin hImg γ
  have hQ0 : Q 0=0 := by
    have he : fairFiniteRowLaw γ (0 : I→ℝ)=0 := by simp [fairFiniteRowLaw]
    rw [show Q 0=fairEncodedSignedLaw T E 0 (hFin _ solidHull_zero) (hImg _ solidHull_zero) from
      fairRankQ_of_law_eq E hFin hImg solidHull_zero he]
    apply Subtype.ext
    letI : IsFiniteMeasure (E 0) := hFin 0 solidHull_zero
    exact (finite_signed_conversion_congr hZero).trans Measure.toSignedMeasure_zero
  have hAdd (F : Finset I) (w : I→ℝ) (hw : finiteVectorProbability F w)
      (A : Finset I) (hAF : A⊆F) :
      Q w=Q (finiteVectorCut A w)+Q (finiteVectorCut (F\A) w) := by
    let a := fairFiniteRowLaw γ (finiteVectorCut A w)
    let b := fairFiniteRowLaw γ (finiteVectorCut (F\A) w)
    have he : fairFiniteRowLaw γ w=a+b := fairFiniteRowLaw_cut_add γ hAF hw
    have hS : InMeasureSolidHull P p μ (a+b) :=
      he ▸ fairFiniteRowLaw_solid hp (fun i=>(hγ i).1) w hw.1 (fairFiniteRowLaw_sum_full hw).le
    have ha := hS.downward hp (Measure.le_add_right le_rfl)
    have hb := hS.downward hp (Measure.le_add_left le_rfl)
    have hAB : a ⟂ₘ b := fairFiniteRowLaw_mutualSingular hC (fun i=>(hγ i).2) hD A (F\A)
      Finset.disjoint_sdiff (finiteVectorCut A w) (finiteVectorCut (F\A) w)
      finiteVectorCut_outside finiteVectorCut_outside
    have ha' := fairRankQ_onHull E hFin hImg ha
    have hb' := fairRankQ_onHull E hFin hImg hb
    rw [show Q w=_ from fairRankQ_of_law_eq E hFin hImg hS he,
      show Q (finiteVectorCut A w)=_ from ha',show Q (finiteVectorCut (F\A) w)=_ from hb']
    apply Subtype.ext
    letI := hFin _ hS
    letI := hFin _ ha
    letI := hFin _ hb
    exact (finite_signed_conversion_congr (hDisAdd a b hS hAB)).trans (Measure.toSignedMeasure_add _ _)
  have H (F : Finset I) (hF : F.card<(Finset.univ : Finset I).card)
      (w : I→ℝ) (hw : finiteVectorProbability F w) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      let σ := fairDecodedVariation D p (Q (t • w)-t • Q w)
      σ ≪ μ.restrict X ∧ ∀ W,MeasurableSet W → (σ W).toReal^2≤16*(μ W).toReal*(θ W).toReal := by
    obtain ⟨j,hj⟩ : ∃ j,j∉F := by
      by_contra! h
      exact (not_le_of_gt hF) (Finset.card_le_card (fun j _=>h j))
    let a := fairFiniteRowLaw γ w
    let a₂ : Measure S := ENNReal.ofReal t • a
    have ha : PartialAvailableRow P p μ X a :=
      fairFiniteRowLaw_partial hp (fun i=>(hγ i).1) w hw.1 (fairFiniteRowLaw_sum_full hw)
    have hHull : InMeasureSolidHull P p μ a := ⟨ha.1,ha.2.le.trans Measure.restrict_le_self⟩
    have ha₂ := hHull.downward hp (fairENNRealScale_le t ht.2 a)
    have hDj : a ⟂ₘ γ j := by
      rw [←fairFiniteRowLaw_unit γ j]
      exact fairFiniteRowLaw_mutualSingular hC (fun i=>(hγ i).2) hD F {j}
        (Finset.disjoint_singleton_right.mpr hj) w (finiteVectorUnit j) hw.2.1 finiteVectorCut_outside
    have hQA : Q w=fairEncodedSignedLaw T E _ (hFin _ hHull) (hImg _ hHull) :=
      fairRankQ_onHull E hFin hImg hHull
    have hQA₂ : Q (t • w)=fairEncodedSignedLaw T E _ (hFin _ ha₂) (hImg _ ha₂) :=
      fairRankQ_of_law_eq E hFin hImg ha₂ (fairFiniteRowLaw_smul γ w t ht.1)
    dsimp only
    rw [hQA,hQA₂]
    let σ := fairDecodedVariation D p
      (fairEncodedSignedLaw T E a₂ (hFin _ ha₂) (hImg _ ha₂) -
        t • fairEncodedSignedLaw T E a (hFin _ hHull) (hImg _ hHull))
    letI : IsFiniteMeasure (E a₂) := hFin _ ha₂
    letI : IsFiniteMeasure (E a) := hFin _ hHull
    have hDom := fairDecodedVariation_scaled_diff_le D hp (E a₂) (E a) (hImg _ ha₂) (hImg _ hHull) t ht.1
    change σ≤(D.map (E a₂)).map p+t.toNNReal • (D.map (E a)).map p at hDom
    rw [hRec a₂ ha₂,hRec a hHull,ha.2,show a₂=ENNReal.ofReal t • a from rfl,
      Measure.map_smul _ hp.aemeasurable,ha.2] at hDom
    have hAC : σ ≪ μ.restrict X := hDom.absolutelyContinuous.trans
      (Measure.smul_absolutelyContinuous.add_left ((Measure.AbsolutelyContinuous.refl _).smul_left _))
    refine ⟨hAC,?_⟩
    intro W hW
    have hP := hProper a (γ j) ha (hγ j).1 hDj t ht (W∩X) inter_subset_right (hW.inter hX)
    change (σ W).toReal^2≤_
    rw [fairGauge_patch_inside_of_AC hW hX hAC]
    refine hP.trans ?_
    have hm : (μ (W∩X)).toReal≤(μ W).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_left)
    have hTh : (θ (W∩X)).toReal≤(θ W).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_left)
    gcongr
  exact fair_balanced_decoded_patch_bound D hp μ θ hθ Q Finset.univ hQ0 hAdd
    (fun F _ hF w hw t ht=>(H F hF w hw t ht).1.trans Measure.restrict_le_self.absolutelyContinuous)
    (fun F _ hF w hw t ht=>(H F hF w hw t ht).2)
    n (by simpa using hn) hv hW

#print axioms fairFiniteRankUniformPatchUpper
end FairFiniteRankUniform

section FairQuadraticBandCap
variable {B : Type*} [MeasurableSpace B]
set_option maxHeartbeats 600000
set_option linter.style.haveILetI false

theorem fairDyadicRankDepth (m : ℕ) (hm : 2≤m) :
    ∃ d : ℕ,m≤2^d ∧ (d:ℝ)≤2*(Real.log (m:ℝ)/Real.log 2) := by
  let d := (Nat.log 2 m).succ
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨d,(Nat.lt_pow_succ_log_self (by decide) m).le,?_⟩
  have hlo : (2:ℝ)^(Nat.log 2 m)≤m := by
    exact_mod_cast Nat.pow_log_le_self 2 (show m≠0 by omega)
  have h₁ := Real.log_le_log (show (0:ℝ)<2^(Nat.log 2 m) by positivity) hlo
  rw [Real.log_pow] at h₁
  have h₁' := (le_div_iff₀ hlog).mpr h₁
  have h₂ : Real.log 2≤Real.log (m:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have h₂' : (1:ℝ)≤Real.log (m:ℝ)/Real.log 2 := by apply (le_div_iff₀ hlog).mpr; simpa using h₂
  dsimp [d]
  push_cast
  linarith

def fairSquareRadius (μ θ : Measure B) (x : B) : ℝ :=
  Real.sqrt (clippedUnitDensity μ θ x)

theorem fairSquareRadius_bounds (μ θ : Measure B) (x : B) : fairSquareRadius μ θ x∈Icc (0:ℝ) 1 :=
  ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (clippedUnitDensity_bounds _ _ _).2⟩

theorem fairSquareRadius_measurable (μ θ : Measure B) : Measurable (fairSquareRadius μ θ) :=
  (clippedUnitDensity_measurable _ _).sqrt

theorem fairSquareRadius_budget (μ θ : Measure B) [IsFiniteMeasure μ] (hθ : θ≤μ) :
    (∫ x,(fairSquareRadius μ θ x)^2 ∂μ)=(θ univ).toReal := by
  have hEq (x : B) : (fairSquareRadius μ θ x)^2=clippedUnitDensity μ θ x :=
    Real.sq_sqrt (clippedUnitDensity_bounds _ _ _).1
  simp_rw [hEq]
  rw [←threshold_real_weight_mass μ (clippedUnitDensity_measurable _ _) (clippedUnitDensity_bounds _ _),
    clippedUnitDensity_rep _ _ hθ]

theorem fairSquareRootController_radius (μ θ : Measure B) [IsFiniteMeasure μ] (hθ : θ≤μ) :
    fairSquareRootController μ θ=μ.withDensity (fun x=>ENNReal.ofReal (4*fairSquareRadius μ θ x)) := by
  unfold fairSquareRootController
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_le_one_of_le hθ] with x hx
  change θ.rnDeriv μ x≤(1:ℝ≥0∞) at hx
  simp [fairSquareRadius,clippedUnitDensity,min_eq_left hx]

theorem fairCappedQuadraticControl (μ σ θ : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (hθ : θ≤μ) (d : ℕ)
    (hP : σ≤(2 : ℝ≥0∞) • μ)
    (hQ : ∀ W,MeasurableSet W → (σ W).toReal≤2*(d:ℝ)*(fairSquareRootController μ θ W).toReal) :
    (2 : ℝ≥0∞)⁻¹ • σ ≤ μ.withDensity (fun x=>ENNReal.ofReal (min 1 (4*(d:ℝ)*fairSquareRadius μ θ x))) := by
  let h := fairSquareRadius μ θ
  have hS := fairSquareRootController_le μ θ hθ
  letI : IsFiniteMeasure ((4 : ℝ≥0∞) • μ) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩
  letI : IsFiniteMeasure (fairSquareRootController μ θ) := isFiniteMeasure_of_le _ hS
  let ρ := (2 : ℝ≥0∞)⁻¹ • σ
  let k : ℝ := 2*(d:ℝ)
  have hk : 0≤k := by dsimp [k]; positivity
  have hρ₁ : ρ≤μ := by
    have hp := smul_mono_right (2:ℝ≥0∞)⁻¹ hP
    rwa [smul_smul,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_smul] at hp
  have h₂ : σ ≤ ENNReal.ofReal k • fairSquareRootController μ θ := by
    refine Measure.le_iff.mpr fun W hW=>?_
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
    simpa only [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hk] using hQ W hW
  have hρ₂ : ρ≤μ.withDensity (fun x=>ENNReal.ofReal (4*(d:ℝ)*h x)) := by
    have hh := smul_mono_right (2:ℝ≥0∞)⁻¹ h₂
    have hm : Measurable (fun x : B=>ENNReal.ofReal (4*fairSquareRadius μ θ x)) :=
      ((measurable_const : Measurable (fun _ : B=>(4:ℝ))).mul
        (fairSquareRadius_measurable μ θ)).ennreal_ofReal
    rw [smul_smul,fairSquareRootController_radius μ θ hθ,←withDensity_smul _ hm] at hh
    refine hh.trans_eq (congrArg (fun f=> μ.withDensity f) ?_)
    funext x
    have hN : 0≤h x := (fairSquareRadius_bounds μ θ x).1
    rw [Pi.smul_apply,smul_eq_mul]
    change ((2:ℝ≥0∞)⁻¹*ENNReal.ofReal k)*ENNReal.ofReal (4*h x)=_
    rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),
      ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_mul (mul_nonneg (by norm_num) hk)]
    congr 1
    dsimp [k]
    ring
  have hAC : ρ≪μ := hρ₁.absolutelyContinuous
  have hf := Measure.measurable_rnDeriv ρ μ
  have hF₁ := Measure.rnDeriv_le_one_of_le hρ₁
  have hF₂ : ρ.rnDeriv μ≤ᵐ[μ] (fun x=>ENNReal.ofReal (4*(d:ℝ)*h x)) := by
    apply finite_density_comparison hf
    rwa [Measure.withDensity_rnDeriv_eq ρ μ hAC]
  change ρ≤_
  rw [←Measure.withDensity_rnDeriv_eq ρ μ hAC]
  apply withDensity_mono
  filter_upwards [hF₁,hF₂] with x hx hx'
  rw [ENNReal.ofReal_min,ENNReal.ofReal_one]
  exact le_min hx hx'

#print axioms fairDyadicRankDepth
#print axioms fairCappedQuadraticControl
end FairQuadraticBandCap

section FairRankSectionComparison
universe us ub uy uo ui
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo} {I : Type ui}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
variable {P : Y→Measure S} {T : Y→Measure Ω} [∀ y,IsFiniteMeasure (P y)]
variable [∀ y,IsFiniteMeasure (T y)]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 650000
set_option linter.style.haveILetI false

local instance fairMeasure_smul_ofReal_finite {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsFiniteMeasure ν] (r : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal r • ν) := ⟨by
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

local instance fairMeasure_finset_sum_finite {A J : Type*} [MeasurableSpace A]
    (f : J→Measure A) [∀ j,IsFiniteMeasure (f j)] (s : Finset J) :
    IsFiniteMeasure (∑ j∈s,f j) := ⟨by
  rw [Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.mpr (fun j _=>measure_lt_top _ _)⟩

local instance fairFiniteRowLaw_finite {A J : Type*} [MeasurableSpace A] [Fintype J]
    (γ : J→Measure A) [∀ j,IsFiniteMeasure (γ j)] (w : J→ℝ) :
    IsFiniteMeasure (fairFiniteRowLaw γ w) := inferInstanceAs
      (IsFiniteMeasure (∑ j,ENNReal.ofReal (w j) • γ j))

theorem fairPositiveArrow_finiteRowLaw (F : PositiveBandArrow P T)
    (γ : I→Measure S) [∀ i,IsFiniteMeasure (γ i)] (v : I→ℝ) :
    F.map (fairFiniteRowLaw γ v)=fairFiniteRowLaw (fun i=>F.map (γ i)) v := by
  unfold fairFiniteRowLaw
  have he (A : Finset I) :
      F.map (∑ i∈A,ENNReal.ofReal (v i) • γ i)=∑ i∈A,ENNReal.ofReal (v i) • F.map (γ i) := by
    induction A using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using F.zero
    | @insert i A hi ih =>
      have hf := F.fair_map_congr (Finset.sum_insert (f:=fun j=>ENNReal.ofReal (v j) • γ j) hi)
      rw [hf,F.add,ih,Finset.sum_insert hi]
      exact congrArg (fun μ : Measure Ω=>μ+(∑ j∈A,ENNReal.ofReal (v j) • F.map (γ j)))
        (F.smul (v i).toNNReal (γ i))
  exact he _

theorem fairFiniteSectionAffine_readout (F : PositiveBandArrow P T)
    {γ : I→Measure S} [∀ i,IsFiniteMeasure (γ i)]
    (hγ : ∀ i,CountablyGeneratedAC P (γ i)) (v : I→ℝ) (hv : ∀ i,0≤v i) :
    let a := fairFiniteRowLaw γ v
    let ha := fairFiniteRowLaw_generated hγ v
    letI := F.finite a ha
    letI (i : I) := F.finite (γ i) (hγ i)
    (F.map a).toSignedMeasure =
      ∑ i,(v i) • (F.map (γ i)).toSignedMeasure := by
  dsimp only
  letI : ∀ i,IsFiniteMeasure (F.map (γ i)) := fun i=>F.finite _ (hγ i)
  letI : IsFiniteMeasure (fairFiniteRowLaw (fun i=>F.map (γ i)) v) :=
    inferInstanceAs (IsFiniteMeasure (∑ i,ENNReal.ofReal (v i) • F.map (γ i)))
  letI : IsFiniteMeasure (F.map (fairFiniteRowLaw γ v)) :=
    F.finite _ (fairFiniteRowLaw_generated hγ v)
  refine (finite_signed_conversion_congr (fairPositiveArrow_finiteRowLaw F γ v)).trans ?_
  unfold fairFiniteRowLaw
  let M (i : I) := (v i).toNNReal • F.map (γ i)
  change (∑ i,M i).toSignedMeasure=_
  have hS (A : Finset I) : (∑ i∈A,M i).toSignedMeasure=∑ i∈A,(M i).toSignedMeasure := by
    induction A using Finset.induction_on with
    | empty => simp [Measure.toSignedMeasure_zero]
    | @insert i A hi ih =>
      refine (finite_signed_conversion_congr (Finset.sum_insert (f:=M) hi)).trans ?_
      rw [Measure.toSignedMeasure_add,ih,Finset.sum_insert hi]
  rw [hS]
  apply Finset.sum_congr rfl
  intro i _
  change ((v i).toNNReal • F.map (γ i)).toSignedMeasure=_
  rw [Measure.toSignedMeasure_smul]
  change ((v i).toNNReal:ℝ) • (F.map (γ i)).toSignedMeasure=_
  rw [Real.coe_toNNReal _ (hv i)]

#print axioms fairPositiveArrow_finiteRowLaw
#print axioms fairFiniteSectionAffine_readout
end FairRankSectionComparison

section FairRankConstantComparison
universe us ub uy uo ui
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo} {I : Type ui}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
variable {P : Y→Measure S} {T : Y→Measure Ω} [∀ y,IsFiniteMeasure (P y)]
variable [∀ y,IsFiniteMeasure (T y)]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 780000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

local instance fairMeasure_smul_ofReal_finite' {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsFiniteMeasure ν] (r : ℝ) : IsFiniteMeasure (ENNReal.ofReal r • ν) :=
  ⟨by rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

local instance fairMeasure_finset_sum_finite' {A J : Type*} [MeasurableSpace A]
    (f : J→Measure A) [∀ j,IsFiniteMeasure (f j)] (s : Finset J) :
    IsFiniteMeasure (∑ j∈s,f j) := ⟨by
  rw [Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.mpr (fun j _=>measure_lt_top _ _)⟩

local instance fairFiniteRowLaw_finite' {A J : Type*} [MeasurableSpace A] [Fintype J]
    (γ : J→Measure A) [∀ j,IsFiniteMeasure (γ j)] (w : J→ℝ) :
    IsFiniteMeasure (fairFiniteRowLaw γ w) :=
  inferInstanceAs (IsFiniteMeasure (∑ j,ENNReal.ofReal (w j) • γ j))

theorem fairFiniteRank_constant_actual_section_bound (hp : Measurable p)
    (D : PositiveBandArrow T P) (F : PositiveBandArrow P T) (E : Measure S→Measure Ω)
    (hFin : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hImg : ∀ u,InMeasureSolidHull P p μ u→CountablyGeneratedAC T (E u))
    (hRec : ∀ u (hu : InMeasureSolidHull P p μ u),@D.map (E u) (hFin _ hu)=u)
    (hFrec : ∀ u [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u),
      @D.map (F.map u) (F.finite u hu)=u)
    (hDmass : ∀ u [IsFiniteMeasure u],CountablyGeneratedAC T u→D.map u univ=u univ)
    (θ : Measure B) [IsFiniteMeasure θ] (hθ : θ≤μ) (d : ℕ)
    {X : Set B} (hX : MeasurableSet X)
    (γ : I→Measure S) [∀ i,IsFiniteMeasure (γ i)] (hγ : ∀ i,PartialAvailableRow P p μ X (γ i))
    (hAgree : ∀ i,F.map (γ i)=E (γ i))
    (v : I→ℝ) (hv : ∀ i,0≤v i) (hVsum : ∑ i,v i=1)
    (hTree : let Q := fairRankQ P T p μ E hFin hImg γ
      ∀ W : Set B,MeasurableSet W→fairDecodedPatchGauge D p W (Q v-finiteVectorAffine Q Finset.univ v)≤
        2*(d:ℝ)*(fairSquareRootController μ θ W).toReal) :
    let u := fairFiniteRowLaw γ v
    let hP := fairFiniteRowLaw_partial hp hγ v hv hVsum
    letI := hFin u (⟨hP.1,hP.2.le.trans Measure.restrict_le_self⟩ : InMeasureSolidHull P p μ u)
    letI := F.finite u hP.1
    (((E u).toSignedMeasure-(F.map u).toSignedMeasure).totalVariation univ).toReal/2≤
      ∫ x in X,min 1 (4*(d:ℝ)*fairSquareRadius μ θ x) ∂μ := by
  dsimp only
  let u := fairFiniteRowLaw γ v
  have hu : PartialAvailableRow P p μ X u := fairFiniteRowLaw_partial hp hγ v hv hVsum
  have hU : InMeasureSolidHull P p μ u := ⟨hu.1,hu.2.le.trans Measure.restrict_le_self⟩
  letI : IsFiniteMeasure u := inferInstanceAs (IsFiniteMeasure (fairFiniteRowLaw γ v))
  letI : IsFiniteMeasure (E u) := hFin u hU
  letI : IsFiniteMeasure (F.map u) := F.finite u hu.1
  let Q := fairRankQ P T p μ E hFin hImg γ
  let z := (⟨(E u).toSignedMeasure,signed_toSignedMeasure_mem T _ (hImg _ hU)⟩ : signedGeneratedBand T)-
    (⟨(F.map u).toSignedMeasure,signed_toSignedMeasure_mem T _ (F.mem _ hu.1)⟩ : signedGeneratedBand T)
  let σ := fairDecodedVariation D p z
  haveI : IsFiniteMeasure σ := fairDecodedVariation_finite D p z
  have hZ := (signedGeneratedBand_mem_iff T z.val).mp z.property
  have hQ : (Q v).val=(E u).toSignedMeasure := by
    have he : Q v=fairEncodedSignedLaw T E u (hFin u hU) (hImg u hU) := fairRankQ_onHull E hFin hImg hU
    simpa only [fairEncodedSignedLaw] using congrArg Subtype.val he
  have hQ_aff : (finiteVectorAffine Q Finset.univ v).val=(F.map u).toSignedMeasure := by
    haveI (i : I) : IsFiniteMeasure (E (γ i)) := hFin _ ⟨(hγ i).1,(hγ i).2.le.trans Measure.restrict_le_self⟩
    haveI (i : I) : IsFiniteMeasure (F.map (γ i)) := F.finite _ (hγ i).1
    have h1 (i : I) : (Q (finiteVectorUnit i)).val=(E (γ i)).toSignedMeasure := by
      have hu' : InMeasureSolidHull P p μ (γ i) := ⟨(hγ i).1,(hγ i).2.le.trans Measure.restrict_le_self⟩
      have he : Q (finiteVectorUnit i)=fairEncodedSignedLaw T E _ (hFin _ hu') (hImg _ hu') :=
        fairRankQ_of_law_eq E hFin hImg hu' (fairFiniteRowLaw_unit γ i)
      simpa only [fairEncodedSignedLaw] using congrArg Subtype.val he
    unfold finiteVectorAffine
    rw [AddSubmonoidClass.coe_finset_sum,fairFiniteSectionAffine_readout F (fun i=>(hγ i).1) v hv]
    refine Finset.sum_congr rfl fun i _=>?_
    change (v i) • (Q (finiteVectorUnit i)).val=(v i) • (F.map (γ i)).toSignedMeasure
    rw [h1 i,finite_signed_conversion_congr (hAgree i)]
  have hTree' (W : Set B) (hW : MeasurableSet W) :
      (σ W).toReal≤2*(d:ℝ)*(fairSquareRootController μ θ W).toReal := by
    have he : Q v-finiteVectorAffine Q Finset.univ v=z := by
      apply Subtype.ext
      change (Q v).val-(finiteVectorAffine Q Finset.univ v).val=_
      rw [hQ,hQ_aff]
      rfl
    have ht := hTree W hW
    change fairDecodedPatchGauge D p W (Q v-finiteVectorAffine Q Finset.univ v)≤_ at ht
    rw [he] at ht
    exact ht
  have hσX : σ≤(2 : ℝ≥0∞) • μ.restrict X := by
    have h := fairDecodedVariation_difference_le D hp (E u) (F.map u) (hImg _ hU) (F.mem _ hu.1)
    change σ ≤ (D.map (E u)).map p+(D.map (F.map u)).map p at h
    rw [hRec _ hU,hFrec _ hu.1,hu.2,←two_smul ℝ≥0∞] at h
    exact h
  have hσ : σ≤(2 : ℝ≥0∞) • μ :=
    hσX.trans (smul_mono_right _ Measure.restrict_le_self)
  have hMass : σ univ=z.val.totalVariation univ := by
    change ((D.map z.val.totalVariation).map p) univ=_
    rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ,hDmass _ hZ]
  have hθ' : (2 : ℝ≥0∞)⁻¹ • σ ≤
      μ.withDensity (fun x=>ENNReal.ofReal (min 1 (4*(d:ℝ)*fairSquareRadius μ θ x))) :=
    fairCappedQuadraticControl μ σ θ hθ d hσ hTree'
  let e := fun x=>min 1 (4*(d:ℝ)*fairSquareRadius μ θ x)
  have he : Measurable e := measurable_const.min ((measurable_const : Measurable (fun _ : B=>(4*(d:ℝ)))).mul
    (fairSquareRadius_measurable μ θ))
  have he' (x : B) : e x∈Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (mul_nonneg (by positivity) (fairSquareRadius_bounds μ θ x).1),min_le_left _ _⟩
  have hI := threshold_real_weight_mass (μ.restrict X) he he'
  have hI' : ((μ.withDensity fun x=>ENNReal.ofReal (e x)) X).toReal=∫ x in X,e x ∂μ := by
    rw [←Measure.restrict_apply_univ,restrict_withDensity hX]
    exact hI
  letI : IsFiniteMeasure (μ.withDensity (fun x=>ENNReal.ofReal (e x))) :=
    isFiniteMeasure_of_le _ ((withDensity_mono (g:=fun _=>1) (ae_of_all _ fun x=>by
      simpa using ENNReal.ofReal_le_ofReal (he' x).2)).trans_eq withDensity_one)
  have hUσ := fairGauge_patch_inside_of_AC MeasurableSet.univ hX
    (hσX.absolutelyContinuous.trans Measure.smul_absolutelyContinuous)
  rw [univ_inter,hMass] at hUσ
  have hFinal := ENNReal.toReal_mono (measure_ne_top _ _) (hθ' X)
  change (z.val.totalVariation univ).toReal/2≤_
  rw [hUσ]
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,hI'] at hFinal
  simpa [e,div_eq_mul_inv,mul_comm] using hFinal

#print axioms fairFiniteRank_constant_actual_section_bound
end FairRankConstantComparison

section FairFinitePhysicalPasting
variable {S B Ω Y I : Type*} [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} {p : S→B} {μ : Measure B}
set_option maxHeartbeats 600000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairSignedVariation_finset_sum (A : Finset I) (z : I→SignedMeasure Ω) :
    (∑ i∈A,z i).totalVariation≤∑ i∈A,(z i).totalVariation := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [SignedMeasure.totalVariation_zero]
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (fairTotalVariation_add_le _ _).trans (add_le_add le_rfl ih)

theorem fairNonlinear_finite_cut_sum [Fintype I] (hp : Measurable p) (E : Measure S→Measure Ω)
    (hZero : E 0=0)
    (hDisAdd : ∀ u v,InMeasureSolidHull P p μ (u+v)→u ⟂ₘ v→E (u+v)=E u+E v)
    {u : Measure S} (hu : InMeasureSolidHull P p μ u)
    (A : I→Set S) (hA : ∀ i,MeasurableSet (A i)) (hD : Pairwise (Disjoint on A))
    (hU : ⋃ i,A i=univ) :
    E u=∑ i,E (u.restrict (A i)) := by
  classical
  let v (i : I) := u.restrict (A i)
  have hSum : ∑ i,v i=u := by
    rw [←Measure.sum_fintype]
    change Measure.sum (fun i=>u.restrict (A i))=u
    rw [←Measure.restrict_iUnion hD hA,hU,Measure.restrict_univ]
  have hSub (F : Finset I) : (∑ i∈F,v i)≤u := by
    rw [←hSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) (fun _ _ _=>bot_le)
  have hPair (i : I) (F : Finset I) (hi : i∉F) :
      v i ⟂ₘ ∑ j∈F,v j := by
    have hNu : ∀ j∈F,v i ⟂ₘ v j := by
      intro j hj
      refine ⟨(A i)ᶜ,(hA i).compl,?_,?_⟩
      · change (u.restrict (A i)) (A i)ᶜ=0
        rw [Measure.restrict_apply (hA i).compl,compl_inter_self,measure_empty]
      · have hd := hD (show i≠j from fun h=>hi (h.symm ▸ hj))
        change (u.restrict (A j)) (A i)ᶜᶜ=0
        rw [compl_compl,Measure.restrict_apply (hA i),hd.inter_eq,measure_empty]
    induction F using Finset.induction_on with
    | empty => simp
    | @insert j G hj ih =>
      rw [Finset.sum_insert hj]
      exact (hNu j (Finset.mem_insert_self _ _)).add_right
        (ih (fun hh=>hi (Finset.mem_insert_of_mem hh))
          (fun k hk=>hNu k (Finset.mem_insert_of_mem hk)))
  have hE (F : Finset I) : E (∑ i∈F,v i)=∑ i∈F,E (v i) := by
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hZero
    | @insert i F hi ih =>
      have hH : InMeasureSolidHull P p μ (v i+(∑ j∈F,v j)) := by
        rw [← Finset.sum_insert hi]
        exact hu.downward hp (hSub _)
      rw [Finset.sum_insert hi,Finset.sum_insert hi,hDisAdd _ _ hH (hPair i F hi),ih]
  exact (congrArg E hSum.symm).trans (hE Finset.univ)

#print axioms fairNonlinear_finite_cut_sum
end FairFinitePhysicalPasting

section FairPhysicalPastedComparison
variable {S B Ω Y I : Type*} [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω} {p : S→B} {μ : Measure B}
set_option maxHeartbeats 780000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

local instance fairFiniteMeasureSum_finite {S J : Type*} [MeasurableSpace S]
    (f : J→Measure S) [∀ j,IsFiniteMeasure (f j)] (s : Finset J) :
    IsFiniteMeasure (∑ j∈s,f j) := ⟨by
  rw [Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.mpr (fun j _=>measure_lt_top _ _)⟩

theorem fairFiniteMeasureSum_toSigned {J : Type*} (A : Finset J) (r : J→Measure Ω)
    [∀ j,IsFiniteMeasure (r j)] :
    (∑ j∈A,r j).toSignedMeasure=∑ j∈A,(r j).toSignedMeasure := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [Measure.toSignedMeasure_zero]
  | @insert j A hj ih =>
      refine (finite_signed_conversion_congr (Finset.sum_insert (f:=r) hj)).trans ?_
      rw [Measure.toSignedMeasure_add,ih,Finset.sum_insert hj]

theorem fairPositiveArrow_finite_sum (F : PositiveBandArrow P T)
    (r : I→Measure S) [∀ i,IsFiniteMeasure (r i)] (A : Finset I) :
    F.map (∑ i∈A,r i)=∑ i∈A,F.map (r i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using F.zero
  | @insert i A hi ih =>
    rw [F.fair_map_congr (Finset.sum_insert (f:=r) hi),F.add,ih,Finset.sum_insert hi]

theorem fairPastedRankPerturbationBound [Fintype I] (hp : Measurable p) (E : Measure S→Measure Ω)
    (hZero : E 0=0)
    (hDisAdd : ∀ u v,InMeasureSolidHull P p μ (u+v)→u ⟂ₘ v→E (u+v)=E u+E v)
    (hFin : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (F : PositiveBandArrow P T) (u : Measure S) [IsFiniteMeasure u]
    (hu : InMeasureSolidHull P p μ u)
    (A : I→Set S) (hA : ∀ i,MeasurableSet (A i)) (hD : Pairwise (Disjoint on A)) (hU : ⋃ i,A i=univ) :
    letI := hFin u hu
    letI := F.finite u hu.1
    let v := fun i=>u.restrict (A i)
    letI (i : I) := hFin (v i) (hu.downward hp Measure.restrict_le_self)
    letI (i : I) := F.finite (v i) (hu.1.mono Measure.restrict_le_self)
    (((E u).toSignedMeasure-(F.map u).toSignedMeasure).totalVariation univ).toReal/2≤
      ∑ i,(((E (v i)).toSignedMeasure-(F.map (v i)).toSignedMeasure).totalVariation univ).toReal/2 := by
  dsimp only
  let v (i : I) := u.restrict (A i)
  letI : IsFiniteMeasure (E u) := hFin u hu
  letI : IsFiniteMeasure (F.map u) := F.finite u hu.1
  letI (i : I) : IsFiniteMeasure (E (v i)) := hFin _ (hu.downward hp Measure.restrict_le_self)
  letI (i : I) : IsFiniteMeasure (F.map (v i)) := F.finite _ (hu.1.mono Measure.restrict_le_self)
  let z (i : I) := (E (v i)).toSignedMeasure-(F.map (v i)).toSignedMeasure
  have hSum : ∑ i,v i=u := by
    rw [←Measure.sum_fintype]
    change Measure.sum (fun i=>u.restrict (A i))=u
    rw [←Measure.restrict_iUnion hD hA,hU,Measure.restrict_univ]
  have hFE : F.map u=∑ i,F.map (v i) :=
    (F.fair_map_congr hSum.symm).trans (fairPositiveArrow_finite_sum F v Finset.univ)
  have hEE := fairNonlinear_finite_cut_sum hp E hZero hDisAdd hu A hA hD hU
  have hZ : (E u).toSignedMeasure-(F.map u).toSignedMeasure=∑ i,z i := by
    rw [finite_signed_conversion_congr hFE,finite_signed_conversion_congr hEE,
      fairFiniteMeasureSum_toSigned,fairFiniteMeasureSum_toSigned,←Finset.sum_sub_distrib]
  change _ ≤ ∑ i,((z i).totalVariation univ).toReal/2
  rw [hZ,←Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h := fairSignedVariation_finset_sum Finset.univ z
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) (h univ)
  rw [Measure.finsetSum_apply,ENNReal.toReal_sum (fun i _=>measure_ne_top _ _)] at ht
  exact ht

#print axioms fairPastedRankPerturbationBound
end FairPhysicalPastedComparison

section FairVariableWeightedRows
variable {S B I : Type*} [MeasurableSpace S] [MeasurableSpace B] [Fintype I]
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false

def fairVaryingRowLaw (γ : I→Measure S) (p : S→B) (v : B→I→ℝ) : Measure S :=
  ∑ i,(γ i).withDensity (fun x=>ENNReal.ofReal (v (p x) i))

theorem fairVaryingRowLaw_finite (γ : I→Measure S) [∀ i,IsFiniteMeasure (γ i)]
    (p : S→B) (v : B→I→ℝ) (hv : ∀ b i,v b i≤1) :
    IsFiniteMeasure (fairVaryingRowLaw γ p v) := by
  have h (i : I) : (γ i).withDensity (fun x=>ENNReal.ofReal (v (p x) i))≤γ i :=
    (withDensity_mono (g:=fun _=>1) (ae_of_all _ fun x=>by simpa using ENNReal.ofReal_le_ofReal (hv (p x) i))).trans_eq
      withDensity_one
  exact isFiniteMeasure_of_le (∑ i,γ i) (Finset.sum_le_sum (fun i _=>h i))

theorem fairVaryingRowLaw_vary_le (γ : I→Measure S) {p : S→B} (hp : Measurable p)
    (v w : B→I→ℝ) (hw : ∀ i,Measurable (fun b=>w b i))
    (δ : ℝ) (hδ : 0≤δ) (hw' : ∀ b i,0≤w b i)
    (h : ∀ b i,v b i≤w b i+δ) :
    fairVaryingRowLaw γ p v≤fairVaryingRowLaw γ p w+ENNReal.ofReal δ • ∑ i,γ i := by
  unfold fairVaryingRowLaw
  rw [Finset.smul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _=>?_ )
  have hm : Measurable (fun x : S=>ENNReal.ofReal (w (p x) i)) :=
    ((hw i).comp hp).ennreal_ofReal
  rw [←withDensity_const,←withDensity_add_left hm]
  apply withDensity_mono
  filter_upwards with x
  change ENNReal.ofReal (v (p x) i)≤ENNReal.ofReal (w (p x) i)+ENNReal.ofReal δ
  rw [←ENNReal.ofReal_add (hw' (p x) i) hδ]
  exact ENNReal.ofReal_le_ofReal (h (p x) i)

theorem fairVaryingRowLaw_variation_le (γ : I→Measure S) [∀ i,IsFiniteMeasure (γ i)]
    {p : S→B} (hp : Measurable p)
    (v w : B→I→ℝ) (hv : ∀ i,Measurable (fun b=>v b i)) (hw : ∀ i,Measurable (fun b=>w b i))
    (hv' : ∀ b i,v b i∈Icc (0:ℝ) 1) (hw' : ∀ b i,w b i∈Icc (0:ℝ) 1)
    (δ : ℝ) (hδ : 0≤δ) (h : ∀ b i,|v b i-w b i|≤δ) :
    let a := fairVaryingRowLaw γ p v
    let b := fairVaryingRowLaw γ p w
    letI := fairVaryingRowLaw_finite γ p v (fun x i=>(hv' x i).2)
    letI := fairVaryingRowLaw_finite γ p w (fun x i=>(hw' x i).2)
    (a.toSignedMeasure-b.toSignedMeasure).totalVariation≤ENNReal.ofReal (2*δ) • ∑ i,γ i := by
  dsimp only
  let a := fairVaryingRowLaw γ p v
  let b := fairVaryingRowLaw γ p w
  let c := ENNReal.ofReal δ • ∑ i,γ i
  letI : IsFiniteMeasure a := fairVaryingRowLaw_finite γ p v (fun x i=>(hv' x i).2)
  letI : IsFiniteMeasure b := fairVaryingRowLaw_finite γ p w (fun x i=>(hw' x i).2)
  have ha : a-b≤c := Measure.sub_le_of_le_add ((fairVaryingRowLaw_vary_le γ hp v w hw δ hδ
    (fun x i=>(hw' x i).1) (fun x i=>by linarith [(abs_le.mp (h x i)).2])).trans_eq (add_comm _ _))
  have hb : b-a≤c := Measure.sub_le_of_le_add ((fairVaryingRowLaw_vary_le γ hp w v hv δ hδ
    (fun x i=>(hv' x i).1) (fun x i=>by linarith [(abs_le.mp (h x i)).1])).trans_eq (add_comm _ _))
  change (a.toSignedMeasure-b.toSignedMeasure).totalVariation≤_
  rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  have hh : c+c=ENNReal.ofReal (2*δ) • ∑ i,γ i := by
    unfold c
    rw [←add_smul,←ENNReal.ofReal_add hδ hδ,two_mul]
  exact (add_le_add ha hb).trans_eq hh

theorem fairVaryingRowLaw_cell_readout (γ : I→Measure S) {p : S→B} (hp : Measurable p)
    (v : B→I→ℝ) (w : I→ℝ) {W : Set B} (hW : MeasurableSet W) (h : ∀ x∈W,v x=w) :
    (fairVaryingRowLaw γ p v).restrict (p ⁻¹' W)=
      ∑ i,ENNReal.ofReal (w i) • (γ i).restrict (p ⁻¹' W) := by
  unfold fairVaryingRowLaw
  simp_rw [←Measure.sum_fintype]
  rw [Measure.restrict_sum _ (hp hW)]
  congr 1
  funext i
  rw [restrict_withDensity (hp hW),←withDensity_const]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (hp hW)] with x hx
  rw [h (p x) hx]

theorem fairVaryingRowLaw_marginal (γ : I→Measure S) {p : S→B} (hp : Measurable p)
    (m : Measure B) (hγ : ∀ i,(γ i).map p=m) (v : B→I→ℝ)
    (hv : ∀ i,Measurable (fun b=>v b i))
    (hv' : ∀ b,(∀ i,0≤v b i) ∧ ∑ i,v b i=1) :
    (fairVaryingRowLaw γ p v).map p=m := by
  let f (i : I) (x : B) := ENNReal.ofReal (v x i)
  have hf (i : I) : Measurable (f i) := (hv i).ennreal_ofReal
  have hD (x : B) (F : Finset I) : ∑ i∈F,f i x=ENNReal.ofReal (∑ i∈F,v x i) := by
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,ih,
        ENNReal.ofReal_add ((hv' x).1 i) (Finset.sum_nonneg (fun j _=>(hv' x).1 j))]
  unfold fairVaryingRowLaw
  rw [←Measure.sum_fintype,Measure.map_sum hp.aemeasurable]
  have he (i : I) : ((γ i).withDensity (fun x=>ENNReal.ofReal (v (p x) i))).map p=m.withDensity (f i) :=
    (map_withDensity_pullback (γ i) hp (hf i)).trans (by rw [hγ i])
  simp_rw [he]
  rw [←withDensity_tsum hf]
  have ht : (∑' i,f i) = fun _=>1 := by
    funext x
    rw [Pi.tsum_apply (Pi.summable.mpr (fun _=>ENNReal.summable)),tsum_fintype,hD x Finset.univ,(hv' x).2,
      ENNReal.ofReal_one]
  rw [ht]
  exact withDensity_const (μ:=m) 1 |>.trans (one_smul _ _)

theorem fairVaryingRowLaw_generated {Y : Type*} {P : Y→Measure S}
    (γ : I→Measure S) (hP : ∀ i,CountablyGeneratedAC P (γ i)) (p : S→B) (v : B→I→ℝ) :
    CountablyGeneratedAC P (fairVaryingRowLaw γ p v) := by
  rw [fairVaryingRowLaw,←Measure.sum_fintype]
  exact CountablyGeneratedAC.sum (fun i=>(hP i).trans_ac (withDensity_absolutelyContinuous _ _))

#print axioms fairVaryingRowLaw_marginal
#print axioms fairVaryingRowLaw_variation_le
#print axioms fairVaryingRowLaw_cell_readout
section FairOriginalProbabilityWeights
universe us ub ui
variable {S : Type us} {B : Type ub} {I : Type ui}
variable [MeasurableSpace S] [MeasurableSpace B] [Fintype I] [Nonempty I]
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairTrace_map_inj {γ a b : Measure S} {p : S→B} (hp : Measurable p)
    (hTrace : ∀ C : Set S,MeasurableSet C→∃ W : Set B,MeasurableSet W ∧ C=ᵐ[γ] p ⁻¹' W)
    (ha : a≪γ) (hb : b≪γ) (hMap : a.map p=b.map p) :
    a=b := by
  ext C hC
  obtain ⟨W,hW,h⟩ := hTrace C hC
  calc
    a C = a (p ⁻¹' W) := measure_congr (ha.ae_eq h)
    _ = (a.map p) W := (Measure.map_apply hp hW).symm
    _ = (b.map p) W := congrArg (fun μ : Measure B=>μ W) hMap
    _ = b (p ⁻¹' W) := Measure.map_apply hp hW
    _ = b C := measure_congr (hb.ae_eq h.symm)

theorem fairTrace_row_coefficient {γ a : Measure S} {p : S→B} (hp : Measurable p)
    {m : Measure B} [IsFiniteMeasure m]
    (hMap : γ.map p=m) (ha : a≪γ) (hle : a.map p≤m)
    (hTrace : ∀ C : Set S,MeasurableSet C→∃ W : Set B,MeasurableSet W ∧ C=ᵐ[γ] p ⁻¹' W) :
    a=γ.withDensity (fun x=>ENNReal.ofReal (clippedUnitDensity m (a.map p) (p x))) := by
  refine fairTrace_map_inj hp hTrace ha (withDensity_absolutelyContinuous _ _) ?_
  have h := map_withDensity_pullback γ hp (clippedUnitDensity_measurable m (a.map p)).ennreal_ofReal
  change a.map p = (γ.withDensity (fun x=>ENNReal.ofReal (clippedUnitDensity m (a.map p) (p x)))).map p
  exact (h.trans (by rw [hMap,clippedUnitDensity_rep _ _ hle])).symm

theorem fairVaryingRowLaw_of_weights (γ a : I→Measure S) {p : S→B} (hp : Measurable p)
    {m : Measure B} [IsFiniteMeasure m]
    (hγ : ∀ i,(γ i).map p=m) (ha : ∀ i,a i≪γ i) (hSum : ∑ i,(a i).map p=m)
    (hTrace : ∀ i C,MeasurableSet C→∃ W : Set B,MeasurableSet W ∧ C=ᵐ[γ i] p ⁻¹' W) :
    ∃ v : B→I→ℝ, Measurable v ∧
      (∀ b,(∀ i,0≤v b i) ∧ ∑ i,v b i=1) ∧
      (∑ i,a i)=fairVaryingRowLaw γ p v := by
  classical
  let f (b : B) (i : I) := clippedUnitDensity m ((a i).map p) b
  have hf (i : I) : Measurable (fun b=>f b i) := clippedUnitDensity_measurable _ _
  have hM : Measurable f := measurable_pi_iff.mpr hf
  have hLe (i : I) : (a i).map p≤m := by
    exact (Measure.le_sum (fun j=>(a j).map p) i).trans_eq ((Measure.sum_fintype _).trans hSum)
  have hEq (i : I) : m.withDensity (fun b=>ENNReal.ofReal (f b i))=(a i).map p :=
    clippedUnitDensity_rep _ _ (hLe i)
  have hSumF (b : B) (A : Finset I) :
      ∑ i∈A,ENNReal.ofReal (f b i)=ENNReal.ofReal (∑ i∈A,f b i) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,ih,
        ENNReal.ofReal_add (clippedUnitDensity_bounds _ _ b).1
          (Finset.sum_nonneg (fun j _=>(clippedUnitDensity_bounds _ _ b).1))]
  let F (b : B) := ∑ i,f b i
  have hF : Measurable F := Finset.measurable_fun_sum _ (fun i _=>hf i)
  have hmf : m.withDensity (fun b=>ENNReal.ofReal (F b))=m := by
    have ht : (∑' i : I,fun b=>ENNReal.ofReal (f b i)) = fun b=>ENNReal.ofReal (F b) := by
      funext b
      rw [Pi.tsum_apply (Pi.summable.mpr (fun _=>ENNReal.summable)),tsum_fintype,hSumF b Finset.univ]
    rw [←ht,withDensity_tsum (fun i=>(hf i).ennreal_ofReal),Measure.sum_fintype]
    simp_rw [hEq]
    exact hSum
  have hFull : ∀ᵐ b ∂m,F b=1 := by
    have hEq : (fun b=>ENNReal.ofReal (F b))=ᵐ[m] (fun _=> (1:ℝ≥0∞)) :=
      (withDensity_eq_iff_of_sigmaFinite (μ:=m) hF.ennreal_ofReal.aemeasurable measurable_const.aemeasurable).mp
        (hmf.trans (withDensity_const _ |>.trans (one_smul _ _) |>.symm))
    filter_upwards [hEq] with b hb
    have hFb : 0≤F b := Finset.sum_nonneg (fun i _=>(clippedUnitDensity_bounds _ _ b).1)
    simpa only [ENNReal.toReal_ofReal hFb,ENNReal.toReal_one] using congrArg ENNReal.toReal hb
  let g : I→ℝ := Pi.single (Classical.choice ‹Nonempty I›) 1
  let V := {b : B | F b=1}
  have hV : MeasurableSet V := measurableSet_eq_fun hF measurable_const
  let v := V.piecewise f (fun _=>g)
  have hv : Measurable v := hM.piecewise hV measurable_const
  have hvG (b : B) : (∀ i,0≤v b i) ∧ ∑ i,v b i=1 := by
    by_cases hb : b∈V
    · rw [show v b=f b from Set.piecewise_eq_of_mem _ _ _ hb]
      exact ⟨fun i=>(clippedUnitDensity_bounds _ _ b).1,hb⟩
    · rw [show v b=g from Set.piecewise_eq_of_notMem _ _ _ hb]
      exact single_mem_stdSimplex ℝ (Classical.choice ‹Nonempty I›)
  refine ⟨v,hv,hvG,?_⟩
  unfold fairVaryingRowLaw
  refine Finset.sum_congr rfl (fun i _=>?_ )
  refine (fairTrace_row_coefficient hp (hγ i) (ha i) (hLe i) (hTrace i)).trans ?_
  apply withDensity_congr_ae
  have hQ : ∀ᵐ x ∂γ i,F (p x)=1 := ae_of_ae_map hp.aemeasurable ((hγ i).symm ▸ hFull)
  filter_upwards [hQ] with x hx
  rw [show v (p x)=f (p x) from Set.piecewise_eq_of_mem _ _ _ hx]

#print axioms fairVaryingRowLaw_of_weights
end FairOriginalProbabilityWeights

end FairVariableWeightedRows
/-- Finite original-base Borel approximation within the actual
normalized simplex, not normalization after an arbitrary rounding. -/
theorem fairSimplex_real_finite_quantizer {B I : Type*} [MeasurableSpace B]
    [Fintype I] [Nonempty I] (v : B→I→ℝ) (hv : Measurable v)
    (hvG : ∀ b,(∀ i,0≤v b i) ∧ ∑ i,v b i=1)
    (δ : ℝ) (hδ : 0<δ) :
    ∃ (s : Finset (stdSimplex ℝ I)) (q : B→s),Measurable q ∧
      ∀ b i,|v b i-((q b : stdSimplex ℝ I) : I→ℝ) i|<δ := by
  classical
  let K := stdSimplex ℝ I
  letI : Nonempty K := ⟨⟨Pi.single (Classical.choice ‹Nonempty I›) 1,single_mem_stdSimplex ℝ (Classical.choice ‹Nonempty I›)⟩⟩
  let V : B→K := fun b=>⟨v b,hvG b⟩
  have hV : Measurable V := hv.subtype_mk
  obtain ⟨s,q,hq,hQ⟩ :=
    InvariantsUniversality.Transport.FiniteObservable.exists_borel_quantizer (X:=K) δ hδ
  refine ⟨s,q∘V,hq.comp hV,?_⟩
  intro b i
  have hxy : dist (v b) (((q (V b) : K) : I→ℝ)) < δ := hQ (V b)
  have hi := (dist_pi_le_iff (dist_nonneg : 0≤dist (v b) (((q (V b) : K) : I→ℝ)))).mp le_rfl i
  rw [Real.dist_eq] at hi
  exact hi.trans_lt hxy

#print axioms fairSimplex_real_finite_quantizer

section FairVaryingRankFromStepTests
universe us ub uy uo ui
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo} {I : Type ui}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω] [Fintype I] [Nonempty I]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 780000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

local instance fairVaryingFiniteSum {A J : Type*} [MeasurableSpace A]
    (f : J→Measure A) [∀ j,IsFiniteMeasure (f j)] (s : Finset J) :
    IsFiniteMeasure (∑ j∈s,f j) := ⟨by
  rw [Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.mpr (fun j _=>measure_lt_top _ _)⟩

theorem fairSignedVariation_univ_three (a a' b' b : SignedMeasure Ω) :
    ((a-b).totalVariation univ).toReal/2 ≤
      (((a-a').totalVariation univ).toReal+((a'-b').totalVariation univ).toReal+
        ((b-b').totalVariation univ).toReal)/2 := by
  have hz : a-b=(a-a')+(a'-b')+(b'-b) := by abel
  have hZ : (a-b).totalVariation≤(a-a').totalVariation+(a'-b').totalVariation+(b'-b).totalVariation := by
    rw [hz]
    exact (fairTotalVariation_add_le _ _).trans
      (add_le_add (fairTotalVariation_add_le _ _) le_rfl)
  have h := ENNReal.toReal_mono (measure_ne_top _ _) (hZ univ)
  have hSub : (b'-b).totalVariation=(b-b').totalVariation := by
    rw [←neg_sub, SignedMeasure.totalVariation_neg]
  rw [hSub,Measure.add_apply,Measure.add_apply] at h
  have hne : (a-a').totalVariation univ+(a'-b').totalVariation univ≠∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩
  rw [ENNReal.toReal_add hne (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
  linarith

/-- Once actual finite step laws have their uniform section bound, no
extra regularity of the base or host is needed to pass to all actual
measurable simplex coefficients. -/
theorem fairActualVaryingRank_from_finite (hp : Measurable p)
    (F : PositiveBandArrow P T) (E : Measure S→Measure Ω)
    (hFin : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hEd : ∀ u v [IsFiniteMeasure u] [IsFiniteMeasure v]
      (hu : InMeasureSolidHull P p μ u) (hv : InMeasureSolidHull P p μ v),
      letI := hFin u hu
      letI := hFin v hv
      ((E u).toSignedMeasure-(E v).toSignedMeasure).totalVariation univ
        = (u.toSignedMeasure-v.toSignedMeasure).totalVariation univ)
    (hFd : ∀ u v [IsFiniteMeasure u] [IsFiniteMeasure v]
      (hu : CountablyGeneratedAC P u) (hv : CountablyGeneratedAC P v),
      letI := F.finite u hu
      letI := F.finite v hv
      ((F.map u).toSignedMeasure-(F.map v).toSignedMeasure).totalVariation univ
        = (u.toSignedMeasure-v.toSignedMeasure).totalVariation univ)
    {X : Set B} (γ : I→Measure S) [∀ i,IsFiniteMeasure (γ i)]
    (hγ : ∀ i,PartialAvailableRow P p μ X (γ i))
    (C : ℝ)
    (hStep : ∀ w : B→I→ℝ, ∀ hwM : Measurable w,
      (range w).Finite → ∀ hw : ∀ b,(∀ i,0≤w b i) ∧ ∑ i,w b i=1,
      let u := fairVaryingRowLaw γ p w
      let hFull := fairVaryingRowLaw_marginal γ hp (μ.restrict X) (fun i=>(hγ i).2) w
        (fun i=>(measurable_pi_iff.mp hwM) i) hw
      let hGen := fairVaryingRowLaw_generated γ (fun i=>(hγ i).1) p w
      let hu : InMeasureSolidHull P p μ u := ⟨hGen,hFull.le.trans Measure.restrict_le_self⟩
      letI := measure_solidHull_finite hp hu.2
      letI := hFin u hu
      letI := F.finite u hu.1
      (((E u).toSignedMeasure-(F.map u).toSignedMeasure).totalVariation univ).toReal/2≤C)
    (v : B→I→ℝ) (hvM : Measurable v) (hv : ∀ b,(∀ i,0≤v b i) ∧ ∑ i,v b i=1) :
    let u := fairVaryingRowLaw γ p v
    let hFull := fairVaryingRowLaw_marginal γ hp (μ.restrict X) (fun i=>(hγ i).2) v
      (fun i=>(measurable_pi_iff.mp hvM) i) hv
    let hu : InMeasureSolidHull P p μ u :=
      ⟨fairVaryingRowLaw_generated γ (fun i=>(hγ i).1) p v,hFull.le.trans Measure.restrict_le_self⟩
    letI := measure_solidHull_finite hp hu.2
    letI := hFin u hu
    letI := F.finite u hu.1
    (((E u).toSignedMeasure-(F.map u).toSignedMeasure).totalVariation univ).toReal/2≤C := by
  dsimp only
  let u := fairVaryingRowLaw γ p v
  have hu : InMeasureSolidHull P p μ u :=
    ⟨fairVaryingRowLaw_generated γ (fun i=>(hγ i).1) p v,
      (fairVaryingRowLaw_marginal γ hp (μ.restrict X) (fun i=>(hγ i).2) v
        (fun i=>(measurable_pi_iff.mp hvM) i) hv).le.trans Measure.restrict_le_self⟩
  letI : IsFiniteMeasure u := measure_solidHull_finite hp hu.2
  letI : IsFiniteMeasure (E u) := hFin _ hu
  letI : IsFiniteMeasure (F.map u) := F.finite _ hu.1
  let M := ((∑ i,γ i) univ).toReal
  have hM : 0≤M := ENNReal.toReal_nonneg
  change (((E u).toSignedMeasure-(F.map u).toSignedMeasure).totalVariation univ).toReal/2≤C
  by_contra! hBad
  let d := (((E u).toSignedMeasure-(F.map u).toSignedMeasure).totalVariation univ).toReal/2-C
  have hd : 0<d := sub_pos.mpr hBad
  let δ := d/(4*(M+1))
  have hδ : 0<δ := div_pos hd (by positivity)
  obtain ⟨s,q,hq,hClose⟩ := fairSimplex_real_finite_quantizer v hvM hv δ hδ
  let w : B→I→ℝ := fun x=>((q x : stdSimplex ℝ I) : I→ℝ)
  have hwM : Measurable w := measurable_subtype_coe.comp (measurable_subtype_coe.comp hq)
  have hwFin : (range w).Finite := (finite_range (fun j : s => ((j : stdSimplex ℝ I) : I→ℝ))).subset
    (fun _ ⟨x,hx⟩=>⟨q x,hx⟩)
  have hw (x : B) : (∀ i,0≤w x i) ∧ ∑ i,w x i=1 := (q x).val.property
  let u' := fairVaryingRowLaw γ p w
  have hu' : InMeasureSolidHull P p μ u' :=
    ⟨fairVaryingRowLaw_generated γ (fun i=>(hγ i).1) p w,
      (fairVaryingRowLaw_marginal γ hp (μ.restrict X) (fun i=>(hγ i).2) w
        (fun i=>(measurable_pi_iff.mp hwM) i) hw).le.trans Measure.restrict_le_self⟩
  letI : IsFiniteMeasure u' := measure_solidHull_finite hp hu'.2
  letI : IsFiniteMeasure (E u') := hFin _ hu'
  letI : IsFiniteMeasure (F.map u') := F.finite _ hu'.1
  have hs x : ∀ i,v x i∈Icc (0:ℝ) 1 := fun i=>mem_Icc_of_mem_stdSimplex (hv x) i
  have ht x : ∀ i,w x i∈Icc (0:ℝ) 1 := fun i=>mem_Icc_of_mem_stdSimplex (hw x) i
  have hf := fairVaryingRowLaw_variation_le γ hp v w (measurable_pi_iff.mp hvM) (measurable_pi_iff.mp hwM)
    hs ht δ hδ.le (fun x i=>(hClose x i).le)
  have htV := ENNReal.toReal_mono (by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (hf univ)
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at htV
  change ((u.toSignedMeasure-u'.toSignedMeasure).totalVariation univ).toReal≤2*δ*M at htV
  have hC := hStep w hwM hwFin hw
  have hTri := fairSignedVariation_univ_three (E u).toSignedMeasure (E u').toSignedMeasure
    (F.map u').toSignedMeasure (F.map u).toSignedMeasure
  rw [hEd u u' hu hu',hFd u u' hu.1 hu'.1] at hTri
  have hGap : d≤2*δ*M := by dsimp only [d]; linarith
  have hδ' : δ*(4*(M+1))=d := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_nonneg hδ.le hM]

#print axioms fairActualVaryingRank_from_finite
end FairVaryingRankFromStepTests

section FairSimpleRankActual
universe us ub uy uo ui
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo} {I : Type ui}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
variable {P : Y→Measure S} {T : Y→Measure Ω} [∀ y,IsFiniteMeasure (P y)]
variable [∀ y,IsFiniteMeasure (T y)]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 850000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairActualSimpleRank_section_bound (hp : Measurable p)
    (D : PositiveBandArrow T P) (F : PositiveBandArrow P T) (E : Measure S→Measure Ω)
    (hFin : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hImg : ∀ u,InMeasureSolidHull P p μ u→CountablyGeneratedAC T (E u))
    (hRec : ∀ u (hu : InMeasureSolidHull P p μ u),@D.map (E u) (hFin _ hu)=u)
    (hFrec : ∀ u [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u),@D.map (F.map u) (F.finite u hu)=u)
    (hDmass : ∀ u [IsFiniteMeasure u],CountablyGeneratedAC T u→D.map u univ=u univ)
    (hZero : E 0=0)
    (hDisAdd : ∀ u v,InMeasureSolidHull P p μ (u+v)→u ⟂ₘ v→E (u+v)=E u+E v)
    (θ : Measure B) [IsFiniteMeasure θ] (hθ : θ≤μ)
    {X : Set B}
    (hProper : ∀ X₀ : Set B,MeasurableSet X₀→
      ∀ a d : Measure S, ∀ ha : PartialAvailableRow P p μ X₀ a,
      PartialAvailableRow P p μ X₀ d→a ⟂ₘ d→∀ (t : ℝ) (ht : t∈Icc (0:ℝ) 1),
      let hHull : InMeasureSolidHull P p μ a := ⟨ha.1,ha.2.le.trans Measure.restrict_le_self⟩
      let tA := ENNReal.ofReal t • a
      let htA := hHull.downward hp (fairENNRealScale_le t ht.2 a)
      let u := fairEncodedSignedLaw T E tA (hFin _ htA) (hImg _ htA)
      let v := fairEncodedSignedLaw T E a (hFin _ hHull) (hImg _ hHull)
      let σ := fairDecodedVariation D p (u-t • v)
      ∀ W⊆X₀,MeasurableSet W → (σ W).toReal^2≤16*(μ W).toReal*(θ W).toReal)
    (hX : MeasurableSet X) (C : I→Set S) (γ : I→Measure S) [∀ i,IsFiniteMeasure (γ i)]
    (hC : ∀ i,MeasurableSet (C i)) (hD : Pairwise (Disjoint on C))
    (hγ : ∀ i,SupportedBaseRow P p μ X (C i) (γ i))
    (hAgree : ∀ i W,MeasurableSet W → F.map ((γ i).restrict (p ⁻¹' W))=E ((γ i).restrict (p ⁻¹' W)))
    (d : ℕ) (hd : Fintype.card I≤2^d)
    (w : B→I→ℝ) (hwM : Measurable w) (hwFin : (range w).Finite)
    (hw : ∀ b,(∀ i,0≤w b i) ∧ ∑ i,w b i=1) :
    let u := fairVaryingRowLaw γ p w
    let hFull := fairVaryingRowLaw_marginal γ hp (μ.restrict X) (fun i=>(hγ i).1.2) w
      (fun i=>(measurable_pi_iff.mp hwM) i) hw
    let hu : InMeasureSolidHull P p μ u :=
      ⟨fairVaryingRowLaw_generated γ (fun i=>(hγ i).1.1) p w,hFull.le.trans Measure.restrict_le_self⟩
    letI := measure_solidHull_finite hp hu.2
    letI := hFin u hu
    letI := F.finite u hu.1
    (((E u).toSignedMeasure-(F.map u).toSignedMeasure).totalVariation univ).toReal/2≤
      ∫ x in X,min 1 (4*(d:ℝ)*fairSquareRadius μ θ x) ∂μ := by
  classical
  dsimp only
  let u := fairVaryingRowLaw γ p w
  have hu : InMeasureSolidHull P p μ u :=
    ⟨fairVaryingRowLaw_generated γ (fun i=>(hγ i).1.1) p w,
      (fairVaryingRowLaw_marginal γ hp (μ.restrict X) (fun i=>(hγ i).1.2) w
        (fun i=>(measurable_pi_iff.mp hwM) i) hw).le.trans Measure.restrict_le_self⟩
  letI : IsFiniteMeasure u := measure_solidHull_finite hp hu.2
  letI : IsFiniteMeasure (E u) := hFin _ hu
  letI : IsFiniteMeasure (F.map u) := F.finite _ hu.1
  let J := ↥(range w)
  letI : Fintype J := hwFin.fintype
  let W (j : J) := w ⁻¹' {j.val}
  let A (j : J) := p ⁻¹' W j
  have hW (j : J) : MeasurableSet (W j) := hwM (measurableSet_singleton _)
  have hWdis : Pairwise (Disjoint on W) := by
    intro j k hjk
    refine Set.disjoint_left.mpr fun x hx hy=>hjk (Subtype.ext ?_)
    exact (mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy)
  have hWU : ⋃ j,W j=univ := by
    ext b
    exact ⟨fun _=>mem_univ _,fun _=>mem_iUnion.mpr ⟨⟨w b,mem_range_self b⟩,by simp [W]⟩⟩
  have hA (j : J) : MeasurableSet (A j) := hp (hW j)
  have hAD : Pairwise (Disjoint on A) := fun i j hij=>(hWdis hij).preimage p
  have hAU : ⋃ j,A j=univ := by change (⋃ j,p ⁻¹' W j)=_; rw [←preimage_iUnion,hWU,preimage_univ]
  let uB (j : J) := u.restrict (A j)
  letI (j : J) : IsFiniteMeasure (E (uB j)) :=
    hFin _ (hu.downward hp Measure.restrict_le_self)
  letI (j : J) : IsFiniteMeasure (F.map (uB j)) := F.finite _ (hu.1.mono Measure.restrict_le_self)
  let e := fun x=>min 1 (4*(d:ℝ)*fairSquareRadius μ θ x)
  have heM : Measurable e :=
    measurable_const.min ((measurable_const : Measurable (fun _ : B=>(4*(d:ℝ)))).mul
      (fairSquareRadius_measurable μ θ))
  have heI : Integrable e μ := threshold_real_bounded_integrable _ heM
    (fun x=>⟨le_min zero_le_one (mul_nonneg (by positivity) (fairSquareRadius_bounds μ θ x).1),min_le_left _ _⟩)
  have hCells (j : J) :
      (((E (uB j)).toSignedMeasure-(F.map (uB j)).toSignedMeasure).totalVariation univ).toReal/2≤
        ∫ x in X∩W j,e x ∂μ := by
    let γ' (i : I) := (γ i).restrict (A j)
    letI (i : I) : IsFiniteMeasure (γ' i) := inferInstanceAs (IsFiniteMeasure ((γ i).restrict (A j)))
    have hγ' (i : I) : SupportedBaseRow P p μ (X∩W j) (C i) (γ' i) := by
      refine ⟨⟨(hγ i).1.1.mono Measure.restrict_le_self,?_⟩,Measure.restrict_le_self.absolutelyContinuous (hγ i).2⟩
      change ((γ i).restrict (p ⁻¹' W j)).map p=_
      rw [←Measure.restrict_map hp (hW j),(hγ i).1.2,Measure.restrict_restrict (hW j),inter_comm]
    obtain ⟨b,hb⟩ := j.property
    have hw' : finiteVectorProbability Finset.univ j.val := by
      rw [←hb]
      exact ⟨(hw b).1,fun _ hf=>False.elim (hf (Finset.mem_univ _)),(hw b).2⟩
    have hC' : (uB j)=fairFiniteRowLaw γ' j.val := fairVaryingRowLaw_cell_readout γ hp w j.val (hW j)
      (fun x hx=>mem_singleton_iff.mp hx)
    have hRes := fairFiniteRank_constant_actual_section_bound hp D F E hFin hImg hRec hFrec hDmass θ hθ d
      (hX.inter (hW j)) γ' (fun i=>(hγ' i).1) (fun i=>hAgree i (W j) (hW j)) j.val hw'.1 hw'.2.2
      (fun U hU=>fairFiniteRankUniformPatchUpper hp hFin hImg hRec hZero hDisAdd θ hθ (hX.inter (hW j))
        (hProper (X∩W j) (hX.inter (hW j))) C γ' hC hD hγ' d hd j.val hw' hU)
    let a := fairFiniteRowLaw γ' j.val
    have hG : InMeasureSolidHull P p μ a := by
      change InMeasureSolidHull P p μ (fairFiniteRowLaw γ' j.val)
      rw [←hC']
      exact hu.downward hp Measure.restrict_le_self
    letI : IsFiniteMeasure a := measure_solidHull_finite hp hG.2
    letI : IsFiniteMeasure (E a) := hFin _ hG
    letI : IsFiniteMeasure (F.map a) := F.finite _ hG.1
    have hSa : (E (uB j)).toSignedMeasure=(E a).toSignedMeasure :=
      finite_signed_conversion_congr (congrArg E hC')
    have hSb : (F.map (uB j)).toSignedMeasure=(F.map a).toSignedMeasure :=
      finite_signed_conversion_congr (F.fair_map_congr hC')
    rw [hSa,hSb]
    exact hRes
  have hPasted := fairPastedRankPerturbationBound hp E hZero hDisAdd hFin F u hu A hA hAD hAU
  have hSplit : (⋃ j,X∩W j)=X := by rw [←inter_iUnion,hWU,inter_univ]
  have hDis : Pairwise (Disjoint on fun j=>X∩W j) :=
    fun i j h=>(hWdis h).mono inter_subset_right inter_subset_right
  have hIntegrals := hasSum_integral_iUnion (fun j=>hX.inter (hW j)) hDis heI.integrableOn
  have heq : (∑ j,∫ x in X∩W j,e x ∂μ)=(∫ x in X,e x ∂μ) := by
    calc
      _ = ∑' j : J,∫ x in X∩W j,e x ∂μ := (tsum_fintype _).symm
      _ = ∫ x in ⋃ j : J,X∩W j,e x ∂μ := hIntegrals.tsum_eq
      _ = _ := by rw [hSplit]
  exact hPasted.trans ((Finset.sum_le_sum (fun j _=>hCells j)).trans_eq heq)

#print axioms fairActualSimpleRank_section_bound
end FairSimpleRankActual

section FairVaryingRankActual

universe us ub uy uo ui
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo} {I : Type ui}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Nonempty I]
variable {P : Y→Measure S} {T : Y→Measure Ω} [∀ y,IsFiniteMeasure (P y)]
variable [∀ y,IsFiniteMeasure (T y)]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 850000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairActualVaryingRank_section_bound (hp : Measurable p)
    (D : PositiveBandArrow T P) (F : PositiveBandArrow P T) (E : Measure S→Measure Ω)
    (hFin : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hImg : ∀ u,InMeasureSolidHull P p μ u→CountablyGeneratedAC T (E u))
    (hRec : ∀ u (hu : InMeasureSolidHull P p μ u),@D.map (E u) (hFin _ hu)=u)
    (hFrec : ∀ u [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u),@D.map (F.map u) (F.finite u hu)=u)
    (hDmass : ∀ u [IsFiniteMeasure u],CountablyGeneratedAC T u→D.map u univ=u univ)
    (hZero : E 0=0)
    (hDisAdd : ∀ u v,InMeasureSolidHull P p μ (u+v)→u ⟂ₘ v→E (u+v)=E u+E v)
    (hEd : ∀ u v [IsFiniteMeasure u] [IsFiniteMeasure v]
      (hu : InMeasureSolidHull P p μ u) (hv : InMeasureSolidHull P p μ v),
      letI := hFin u hu
      letI := hFin v hv
      ((E u).toSignedMeasure-(E v).toSignedMeasure).totalVariation univ
        = (u.toSignedMeasure-v.toSignedMeasure).totalVariation univ)
    (hFd : ∀ u v [IsFiniteMeasure u] [IsFiniteMeasure v]
      (hu : CountablyGeneratedAC P u) (hv : CountablyGeneratedAC P v),
      letI := F.finite u hu
      letI := F.finite v hv
      ((F.map u).toSignedMeasure-(F.map v).toSignedMeasure).totalVariation univ
        = (u.toSignedMeasure-v.toSignedMeasure).totalVariation univ)
    (θ : Measure B) [IsFiniteMeasure θ] (hθ : θ≤μ)
    {X : Set B}
    (hProper : ∀ X₀ : Set B,MeasurableSet X₀→
      ∀ a d : Measure S, ∀ ha : PartialAvailableRow P p μ X₀ a,
      PartialAvailableRow P p μ X₀ d→a ⟂ₘ d→∀ (t : ℝ) (ht : t∈Icc (0:ℝ) 1),
      let hHull : InMeasureSolidHull P p μ a := ⟨ha.1,ha.2.le.trans Measure.restrict_le_self⟩
      let tA := ENNReal.ofReal t • a
      let htA := hHull.downward hp (fairENNRealScale_le t ht.2 a)
      let u := fairEncodedSignedLaw T E tA (hFin _ htA) (hImg _ htA)
      let v := fairEncodedSignedLaw T E a (hFin _ hHull) (hImg _ hHull)
      let σ := fairDecodedVariation D p (u-t • v)
      ∀ W⊆X₀,MeasurableSet W → (σ W).toReal^2≤16*(μ W).toReal*(θ W).toReal)
    (hX : MeasurableSet X) (C : I→Set S) (γ : I→Measure S) [∀ i,IsFiniteMeasure (γ i)]
    (hC : ∀ i,MeasurableSet (C i)) (hD : Pairwise (Disjoint on C))
    (hγ : ∀ i,SupportedBaseRow P p μ X (C i) (γ i))
    (hAgree : ∀ i W,MeasurableSet W → F.map ((γ i).restrict (p ⁻¹' W))=E ((γ i).restrict (p ⁻¹' W)))
    (d : ℕ) (hd : Fintype.card I≤2^d)
    (w : B→I→ℝ) (hwM : Measurable w)
    (hw : ∀ b,(∀ i,0≤w b i) ∧ ∑ i,w b i=1) :
    let u := fairVaryingRowLaw γ p w
    let hFull := fairVaryingRowLaw_marginal γ hp (μ.restrict X) (fun i=>(hγ i).1.2) w
      (fun i=>(measurable_pi_iff.mp hwM) i) hw
    let hu : InMeasureSolidHull P p μ u :=
      ⟨fairVaryingRowLaw_generated γ (fun i=>(hγ i).1.1) p w,hFull.le.trans Measure.restrict_le_self⟩
    letI := measure_solidHull_finite hp hu.2
    letI := hFin u hu
    letI := F.finite u hu.1
    (((E u).toSignedMeasure-(F.map u).toSignedMeasure).totalVariation univ).toReal/2≤
      ∫ x in X,min 1 (4*(d:ℝ)*fairSquareRadius μ θ x) ∂μ := by
  exact fairActualVaryingRank_from_finite hp F E hFin hEd hFd γ (fun i=>(hγ i).1)
    (∫ x in X,min 1 (4*(d:ℝ)*fairSquareRadius μ θ x) ∂μ)
    (fun w hwM hwFin hw=>fairActualSimpleRank_section_bound hp D F E hFin hImg hRec hFrec hDmass
      hZero hDisAdd θ hθ hProper hX C γ hC hD hγ hAgree d hd w hwM hwFin hw) w hwM hw
#print axioms fairActualVaryingRank_section_bound

end FairVaryingRankActual

section FairRankPatchCoordinateExtraction
universe us ub uy
variable {S : Type us} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 750000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem PositiveSimplexNormalForm.fairRankPatch_coefficients
    (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    {R : ℕ→Set B} (hR : ∀ n,MeasurableSet (R n)) (hA : Antitone R)
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (n : ℕ) (hn : 0<n) (y : Y) :
    let X := R n \ R (n+1)
    let γ := fun j : Fin n=>(z.row j.val).restrict (p ⁻¹' X)
    ∃ v : B→Fin n→ℝ,Measurable v ∧
      (∀ x,(∀ j,0≤v x j) ∧ ∑ j,v x j=1) ∧
      (P y).restrict (p ⁻¹' X) = fairVaryingRowLaw γ p v := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let L := ⋃ m,R m \ R (m+1)
  let X := R n \ R (n+1)
  have hX : MeasurableSet X := (hR n).diff (hR (n+1))
  have hXL : X⊆L := fun _ hx=>mem_iUnion.mpr ⟨n,hx⟩
  let W := p ⁻¹' X
  have hW : MeasurableSet W := hp hX
  let γ' (j : ℕ) := (z.row j).restrict W
  let γ (j : Fin n) := γ' j.val
  let a (j : ℕ) := ((P y).restrict (z.carrier j)).restrict W
  let b (j : Fin n) := a j.val
  have hγ (j : Fin n) : (γ j).map p=μ.restrict X := by
    have hsub : X⊆L ∩ R (j.val+1) :=
      fun _ hx=>⟨hXL hx,hA (show j.val+1≤n from j.isLt) hx.1⟩
    change ((z.row j.val).restrict (p ⁻¹' X)).map p=_
    rw [←Measure.restrict_map hp hX,z.marginal,Measure.restrict_restrict hX,inter_eq_left.mpr hsub]
  have hab : ∀ j,a j≤γ' j := fun j=>Measure.restrict_mono_measure (z.originalDomination y j) _
  have ha0 (j : ℕ) (h : n≤j) : a j=0 := by
    have hdis : X∩(L∩R (j+1))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx.1.2 (hA (by omega : n+1≤j+1) hx.2.2)
    have hγ0 : γ' j=0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [show γ' j univ=(γ' j).map p univ by rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ]]
      change ((z.row j).restrict (p ⁻¹' X)).map p univ=0
      rw [←Measure.restrict_map hp hX,z.marginal,Measure.restrict_restrict hX,hdis,Measure.restrict_empty]
      rfl
    exact le_antisymm ((hab j).trans_eq hγ0) bot_le
  have hSum : Measure.sum a=(P y).restrict W := by
    rw [show Measure.sum a=(Measure.sum (fun j=>(P y).restrict (z.carrier j))).restrict W from
      (Measure.restrict_sum _ hW).symm,←z.decompose (P y) (CountablyGeneratedAC.generator P y),
      Measure.restrict_restrict hW,inter_eq_left.mpr (preimage_mono hXL)]
  have hSumF : ∑ j,b j=(P y).restrict W := by
    ext U hU
    rw [←hSum,Measure.sum_apply _ hU,Measure.finsetSum_apply Finset.univ b U]
    have hE : (∑' j,a j U)=∑ j : Fin n,a j.val U := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>a j U),tsum_eq_sum]
      intro j hj
      rw [ha0 _ (by simpa [Finset.mem_range,not_lt] using hj)]
      rfl
    exact hE.symm
  have hTrace (j : Fin n) (C : Set S) (hC : MeasurableSet C) :
      ∃ U : Set B,MeasurableSet U ∧ C=ᵐ[γ j] p ⁻¹' U := by
    obtain ⟨U,hU,hEq⟩ := z.trace j.val C hC
    exact ⟨U,hU,Measure.restrict_le_self.absolutelyContinuous.ae_eq hEq⟩
  have hBsum : ∑ j,(b j).map p=μ.restrict X := by
    rw [←Measure.sum_fintype,←Measure.map_sum hp.aemeasurable,Measure.sum_fintype,hSumF,
      show W=p ⁻¹' X from rfl,←Measure.restrict_map hp hX,hP]
  obtain ⟨v,hM,hV,hEq⟩ := fairVaryingRowLaw_of_weights γ b hp hγ
    (fun j=>(hab j.val).absolutelyContinuous) hBsum hTrace
  exact ⟨v,hM,hV,hSumF.symm.trans hEq⟩

#print axioms PositiveSimplexNormalForm.fairRankPatch_coefficients
end FairRankPatchCoordinateExtraction

section FairPrescribedIntrinsicRows
universe us ub uy
variable {S : Type us} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 630000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem PositiveSimplexNormalForm.fairPrescribeAllRows
    (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    {L : Set B} {A : ℕ→Set B} (hA : ∀ j,MeasurableSet (A j))
    (z : PositiveSimplexNormalForm P p μ L A) :
    ∃ r : ℕ→SupportedPartialRow (measurablePullbackBase hp) P univ,
      (∀ j,(r j).patch=p ⁻¹' A j) ∧
      (∀ j,sourcePartial (measurablePullbackBase hp) P (r j)=z.row j) ∧
      let S₀ := {s | ∃ j,z.row j≠0 ∧ s=r j}
      (∀ s∈S₀,sourcePartial (measurablePullbackBase hp) P s≠0) ∧
      S₀.Pairwise (Measure.MutuallySingular on sourcePartial (measurablePullbackBase hp) P) := by
  classical
  have hAvailable (j : ℕ) : PartialAvailableRow P p μ (A j) (z.row j) :=
    ⟨z.generated j,z.marginal j⟩
  choose y hy using fun j=>(hAvailable j).exists_full_original_cut hp hP hFull (hA j)
  let r (j : ℕ) : SupportedPartialRow (measurablePullbackBase hp) P univ :=
    ⟨p ⁻¹' A j,MeasurableSpace.measurableSet_comap.mpr ⟨A j,hA j,rfl⟩,y j,by simp⟩
  have he (j : ℕ) : sourcePartial (measurablePullbackBase hp) P (r j)=z.row j := hy j
  refine ⟨r,fun _=>rfl,he,?_⟩
  refine ⟨?_,?_⟩
  · rintro s ⟨j,hj,rfl⟩
    simpa only [he] using hj
  · rintro s ⟨j,hj,rfl⟩ t ⟨k,hk,rfl⟩ hne
    rw [Function.onFun,he,he]
    have hJK : j≠k := fun h=>hne (congrArg r h)
    have hDis := z.disjoint hJK
    exact ⟨(z.carrier j)ᶜ,(z.measurableCarrier j).compl,z.supported j,by
      rw [compl_compl]
      exact measure_mono_null (disjoint_left.mp hDis) (z.supported k)⟩

#print axioms PositiveSimplexNormalForm.fairPrescribeAllRows
end FairPrescribedIntrinsicRows

section FairIntrinsicRankBound
universe us ub uy uo
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω} [∀ y,IsFiniteMeasure (P y)] [Nonempty Y]
variable [∀ y,IsFiniteMeasure (T y)]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 950000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairIntrinsicRank_section_bound (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (D : PositiveBandArrow T P) (F : PositiveBandArrow P T) (E : Measure S→Measure Ω)
    (hFin : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hImg : ∀ u,InMeasureSolidHull P p μ u→CountablyGeneratedAC T (E u))
    (hRec : ∀ u (hu : InMeasureSolidHull P p μ u),@D.map (E u) (hFin _ hu)=u)
    (hFrec : ∀ u [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u),@D.map (F.map u) (F.finite u hu)=u)
    (hDmass : ∀ u [IsFiniteMeasure u],CountablyGeneratedAC T u→D.map u univ=u univ)
    (hZero : E 0=0)
    (hDisAdd : ∀ u v,InMeasureSolidHull P p μ (u+v)→u ⟂ₘ v→E (u+v)=E u+E v)
    (hEd : ∀ u v [IsFiniteMeasure u] [IsFiniteMeasure v]
      (hu : InMeasureSolidHull P p μ u) (hv : InMeasureSolidHull P p μ v),
      letI := hFin u hu
      letI := hFin v hv
      ((E u).toSignedMeasure-(E v).toSignedMeasure).totalVariation univ
        = (u.toSignedMeasure-v.toSignedMeasure).totalVariation univ)
    (hFd : ∀ u v [IsFiniteMeasure u] [IsFiniteMeasure v]
      (hu : CountablyGeneratedAC P u) (hv : CountablyGeneratedAC P v),
      letI := F.finite u hu
      letI := F.finite v hv
      ((F.map u).toSignedMeasure-(F.map v).toSignedMeasure).totalVariation univ
        = (u.toSignedMeasure-v.toSignedMeasure).totalVariation univ)
    (θ : Measure B) [IsFiniteMeasure θ] (hθ : θ≤μ)
    (hProper : ∀ X₀ : Set B,MeasurableSet X₀→
      ∀ a d : Measure S, ∀ ha : PartialAvailableRow P p μ X₀ a,
      PartialAvailableRow P p μ X₀ d→a ⟂ₘ d→∀ (t : ℝ) (ht : t∈Icc (0:ℝ) 1),
      let hHull : InMeasureSolidHull P p μ a := ⟨ha.1,ha.2.le.trans Measure.restrict_le_self⟩
      let tA := ENNReal.ofReal t • a
      let htA := hHull.downward hp (fairENNRealScale_le t ht.2 a)
      let u := fairEncodedSignedLaw T E tA (hFin _ htA) (hImg _ htA)
      let v := fairEncodedSignedLaw T E a (hFin _ hHull) (hImg _ hHull)
      let σ := fairDecodedVariation D p (u-t • v)
      ∀ W⊆X₀,MeasurableSet W → (σ W).toReal^2≤16*(μ W).toReal*(θ W).toReal)
    {R : ℕ→Set B} (hR : ∀ n,MeasurableSet (R n)) (hAnti : Antitone R)
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (hAgree : ∀ j B₀,MeasurableSet B₀ →
      letI := z.row_finite hp j
      F.map ((z.row j).restrict (p ⁻¹' B₀))=E ((z.row j).restrict (p ⁻¹' B₀)))
    (y : Y) (n : ℕ) (hn : 2≤n) :
    let X := R n \ R (n+1)
    let u := (P y).restrict (p ⁻¹' X)
    let hu : InMeasureSolidHull P p μ u :=
      (show InMeasureSolidHull P p μ (P y) from ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩).downward hp
        Measure.restrict_le_self
    letI := hFin u hu
    letI := F.finite u hu.1
    (((E u).toSignedMeasure-(F.map u).toSignedMeasure).totalVariation univ).toReal/2≤
      8*∫ x in X,min 1 ((Real.log (n:ℝ)/Real.log 2)*fairSquareRadius μ θ x) ∂μ := by
  classical
  dsimp only
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let X := R n \ R (n+1)
  have hX : MeasurableSet X := (hR n).diff (hR (n+1))
  let γ (j : Fin n) := (z.row j.val).restrict (p ⁻¹' X)
  let C (j : Fin n) := z.carrier j.val
  haveI (j : ℕ) : IsFiniteMeasure (z.row j) := z.row_finite hp j
  haveI (j : Fin n) : IsFiniteMeasure (γ j) := inferInstanceAs (IsFiniteMeasure ((z.row j.val).restrict (p ⁻¹' X)))
  have hγ (j : Fin n) : SupportedBaseRow P p μ X (C j) (γ j) := by
    let L := ⋃ n,R n \ R (n+1)
    have hS : SupportedBaseRow P p μ (L∩R (j.val+1)) (C j) (z.row j.val) :=
      ⟨⟨z.generated _,z.marginal _⟩,z.supported _⟩
    exact hS.localize hp hX (fun _ hx=>⟨mem_iUnion.mpr ⟨n,hx⟩,hAnti (show j.val+1≤n from j.isLt) hx.1⟩)
  obtain ⟨v,hvM,hv,he⟩ := z.fairRankPatch_coefficients hp hP hR hAnti n (by omega) y
  obtain ⟨d,hd,hLd⟩ := fairDyadicRankDepth n hn
  have hAg (j : Fin n) (W : Set B) (hW : MeasurableSet W) :
      F.map ((γ j).restrict (p ⁻¹' W))=E ((γ j).restrict (p ⁻¹' W)) := by
    change F.map (((z.row j.val).restrict (p ⁻¹' X)).restrict (p ⁻¹' W))=
      E (((z.row j.val).restrict (p ⁻¹' X)).restrict (p ⁻¹' W))
    have he : ((z.row j.val).restrict (p ⁻¹' X)).restrict (p ⁻¹' W)=
        (z.row j.val).restrict (p ⁻¹' (W∩X)) := by rw [Measure.restrict_restrict (hp hW),preimage_inter]
    rw [F.fair_map_congr he,he]
    exact hAgree j.val (W∩X) (hW.inter hX)
  have hBound := fairActualVaryingRank_section_bound hp D F E hFin hImg hRec hFrec hDmass hZero hDisAdd
    hEd hFd θ hθ hProper hX C γ (fun j=>z.measurableCarrier j.val)
    ((z.disjoint).comp_of_injective Fin.val_injective) hγ hAg d (by simpa using hd) v hvM hv
  let u := (P y).restrict (p ⁻¹' X)
  have hu : InMeasureSolidHull P p μ u :=
    (show InMeasureSolidHull P p μ (P y) from ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩).downward hp
      Measure.restrict_le_self
  let a := fairVaryingRowLaw γ p v
  have hE : u=a := he
  have ha : InMeasureSolidHull P p μ a := hE ▸ hu
  letI : IsFiniteMeasure (E u) := hFin _ hu
  letI : IsFiniteMeasure (F.map u) := F.finite _ hu.1
  letI : IsFiniteMeasure a := measure_solidHull_finite hp ha.2
  letI : IsFiniteMeasure (E a) := hFin _ ha
  letI : IsFiniteMeasure (F.map a) := F.finite _ ha.1
  change (((E u).toSignedMeasure-(F.map u).toSignedMeasure).totalVariation univ).toReal/2≤_
  rw [finite_signed_conversion_congr (congrArg E hE),finite_signed_conversion_congr (F.fair_map_congr hE)]
  refine hBound.trans ?_
  let L := Real.log (n:ℝ)/Real.log 2
  let r := fairSquareRadius μ θ
  have hL : 0≤L := by
    dsimp [L]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))) (Real.log_nonneg (by norm_num))
  have hb (c : ℝ) (hc : 0≤c) :
      Integrable (fun x=>min 1 (c*r x)) (μ.restrict X) :=
    threshold_real_bounded_integrable _ (measurable_const.min ((measurable_const : Measurable (fun _ : B=>c)).mul
      (fairSquareRadius_measurable μ θ)))
      (fun x=>⟨le_min zero_le_one (mul_nonneg hc (fairSquareRadius_bounds μ θ x).1),min_le_left _ _⟩)
  rw [←integral_const_mul]
  refine integral_mono (hb _ (by positivity)) ((hb L hL).const_mul 8) (fun x=>?_ )
  change min 1 (4*(d:ℝ)*r x)≤8*min 1 (L*r x)
  by_cases h : 1≤L*r x
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by norm_num)
  · rw [min_eq_right (le_of_not_ge h)]
    have hm : 4*(d:ℝ)≤8*L := by dsimp [L] at *; linarith
    exact (min_le_right _ _).trans
      ((mul_le_mul_of_nonneg_right hm (fairSquareRadius_bounds μ θ x).1).trans_eq (by ring))

#print axioms fairIntrinsicRank_section_bound
end FairIntrinsicRankBound

section FairGlobalDecodedSectionDistance
universe us ub uy uo
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω} [∀ y,IsFiniteMeasure (P y)] [∀ y,IsFiniteMeasure (T y)]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairPhysicalSection_intrinsic_original_cut
    (D : PositiveBandArrow T P) (F : PositiveBandArrow P T)
    {A : PartialRowRepresentation P T p}
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hMass : ∀ u [IsFiniteMeasure u],CountablyGeneratedAC T u → D.map u univ=u univ)
    (hRec : ∀ u [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u),@D.map (F.map u) (F.finite u hu)=u)
    (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u)
    {C : Set S} (hC : MeasurableSet C) :
    letI := F.finite u hu
    F.map (u.restrict C)=finiteBandPart (partialRowBandImage A (sourceEventFamily P C)) (F.map u) := by
  let G := partialRowBandImage A (sourceEventFamily P C)
  let r := u.restrict C
  have hr := hu.mono (Measure.restrict_le_self (s:=C))
  letI : IsFiniteMeasure (F.map u) := F.finite u hu
  letI : IsFiniteMeasure (F.map r) := F.finite _ hr
  have hProj (v : Measure S) [IsFiniteMeasure v] (hv : CountablyGeneratedAC P v)
      [IsFiniteMeasure (F.map v)] : D.map (finiteBandPart G (F.map v))=v.restrict C := by
    have hIt := hA.intertwine (sourceEventFamily P C) (F.map v) (F.mem v hv)
    simpa only [G,hRec v hv,sourceEventFamily_projection hv hC] using hIt
  have hFinMem (a : Measure Ω) [IsFiniteMeasure a] : CountablyGeneratedAC T (finiteBandPart G a) :=
    (finiteBandPart_mem G a).of_generators (partialRowBandImage_mem A _)
  have hProjMass (v : Measure S) [IsFiniteMeasure v] (hv : CountablyGeneratedAC P v)
      [IsFiniteMeasure (F.map v)] : (finiteBandPart G (F.map v)) univ=(v.restrict C) univ := by
    rw [←hMass _ (hFinMem (F.map v)),hProj v hv]
  have hMassF (v : Measure S) [IsFiniteMeasure v] (hv : CountablyGeneratedAC P v)
      [IsFiniteMeasure (F.map v)] : F.map v univ=v univ := by rw [←hMass _ (F.mem v hv),hRec v hv]
  have hId : finiteBandPart G (F.map r)=F.map r := by
    refine Measure.eq_of_le_of_measure_univ_eq (finiteBandPart_le _ _) ?_
    rw [hProjMass r hr,show r.restrict C=r by rw [show r=u.restrict C from rfl,Measure.restrict_restrict hC,inter_self],
      hMassF _ hr]
  have hle : F.map r≤finiteBandPart G (F.map u) :=
    finiteBandPart_greatest G (by rw [←hId]; exact finiteBandPart_mem G _) (F.fair_mono r u Measure.restrict_le_self)
  exact Measure.eq_of_le_of_measure_univ_eq hle ((hMassF _ hr).trans (hProjMass u hu).symm)

theorem fairGlobalSignedDifference_local_actual (hp : Measurable p)
    (D : PositiveBandArrow T P) (F : PositiveBandArrow P T)
    {A : PartialRowRepresentation P T p} (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hMass : ∀ u [IsFiniteMeasure u],CountablyGeneratedAC T u→D.map u univ=u univ)
    (hFrec : ∀ u [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u),@D.map (F.map u) (F.finite u hu)=u)
    (E : Measure S→Measure Ω)
    (hFin : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hImg : ∀ u,InMeasureSolidHull P p μ u→CountablyGeneratedAC T (E u))
    (hECut : ∀ u (hu : InMeasureSolidHull P p μ u) (W : Set B),MeasurableSet W →
      letI := hFin u hu
      E (u.restrict (p ⁻¹' W))=finiteBandPart (partialRowBandImage A (sourceEventFamily P (p ⁻¹' W))) (E u))
    (u : Measure S) [IsFiniteMeasure u] (hu : InMeasureSolidHull P p μ u)
    {W : Set B} (hW : MeasurableSet W) :
    letI := hFin u hu
    letI := F.finite u hu.1
    let a := fairEncodedSignedLaw T E u (hFin u hu) (hImg u hu)
    let b : signedGeneratedBand T := ⟨(F.map u).toSignedMeasure,signed_toSignedMeasure_mem T _ (F.mem _ hu.1)⟩
    let uW := u.restrict (p ⁻¹' W)
    let huW := hu.downward hp (Measure.restrict_le_self (s:=p ⁻¹' W))
    letI := hFin uW huW
    letI := F.finite uW huW.1
    fairDecodedVariation D p (a-b) W=
      ((E uW).toSignedMeasure-(F.map uW).toSignedMeasure).totalVariation univ := by
  dsimp only
  let G := partialRowBandImage A (sourceEventFamily P (p ⁻¹' W))
  letI : IsFiniteMeasure (E u) := hFin _ hu
  letI : IsFiniteMeasure (F.map u) := F.finite u hu.1
  have hRead (a : Measure Ω) [IsFiniteMeasure a] (ha : CountablyGeneratedAC T a) :
      D.map a (p ⁻¹' W)=finiteBandPart G a univ := by
    letI : IsFiniteMeasure (D.map a) := D.finite a ha
    have h := hA.intertwine (sourceEventFamily P (p ⁻¹' W)) a ha
    have hg : CountablyGeneratedAC T (finiteBandPart G a) :=
      (finiteBandPart_mem G a).of_generators (partialRowBandImage_mem A _)
    have hh := h.trans (sourceEventFamily_projection (D.mem a ha) (hp hW))
    rw [←Measure.restrict_apply_univ,←hh,hMass _ hg]
  have hR := fairDecodedVariation_patch_actual D hp hW (fun a _=>finiteBandPart G a)
    (fun a _=>isFiniteMeasure_of_le a (finiteBandPart_le _ _))
    (fun a b _ _=>finiteBandPart_sub G a b) hRead (E u) (F.map u) (hImg _ hu) (F.mem _ hu.1)
  let v := u.restrict (p ⁻¹' W)
  have hv := hu.downward hp (Measure.restrict_le_self (s:=p ⁻¹' W))
  letI : IsFiniteMeasure (E v) := hFin _ hv
  letI : IsFiniteMeasure (F.map v) := F.finite v hv.1
  have h1 : (finiteBandPart G (E u)).toSignedMeasure=(E v).toSignedMeasure :=
    finite_signed_conversion_congr (hECut _ hu W hW).symm
  have h2 : (finiteBandPart G (F.map u)).toSignedMeasure=(F.map v).toSignedMeasure :=
    finite_signed_conversion_congr (fairPhysicalSection_intrinsic_original_cut D F hA hMass hFrec u hu.1 (hp hW)).symm
  rw [h1,h2] at hR
  exact hR

#print axioms fairPhysicalSection_intrinsic_original_cut
#print axioms fairGlobalSignedDifference_local_actual
end FairGlobalDecodedSectionDistance

section FairRankStrataFunctions
variable {B : Type*}
def fairFiniteRankStratum (R : ℕ→Set B) (m : ℕ) : Set B := R (m+2) \ R (m+3)

def fairFiniteRankPart (R : ℕ→Set B) : Set B := ⋃ m,fairFiniteRankStratum R m

def fairFiniteRankLogTwo (R : ℕ→Set B) (x : B) : ℝ :=
  ∑' m : ℕ,(fairFiniteRankStratum R m).indicator
    (fun _=>Real.log ((m+2:ℕ):ℝ)/Real.log 2) x

theorem fairFiniteRankStratum_disjoint {R : ℕ→Set B} (hR : Antitone R) :
    Pairwise (Disjoint on fairFiniteRankStratum R) := by
  intro m n h
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne h with hh|hh
  · exact hx.2 (hR (show m+3≤n+2 by omega) hy.1)
  · exact hy.2 (hR (show n+3≤m+2 by omega) hx.1)

theorem fairFiniteRankLogTwo_spec {R : ℕ→Set B} (hR : Antitone R) {m : ℕ} {x : B}
    (hx : x∈fairFiniteRankStratum R m) :
    fairFiniteRankLogTwo R x=Real.log ((m+2:ℕ):ℝ)/Real.log 2 := by
  unfold fairFiniteRankLogTwo
  rw [tsum_eq_single m]
  · simp [hx]
  · intro b hb
    exact Set.indicator_of_notMem (fun h=>disjoint_left.mp (fairFiniteRankStratum_disjoint hR hb) h hx) _


end FairRankStrataFunctions

section FairRankMeasureAssembly
variable {B : Type*} [MeasurableSpace B]
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairFiniteRankPart_join_infinite {R : ℕ→Set B} (hR : Antitone R) :
    fairFiniteRankPart R ∪ (⋂ n,R n)=R 2 := by
  have he : fairFiniteRankPart R=(⋃ n,R n \ R (n+1))∩R 2 := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨n+2,hn⟩,hR (show 2≤n+2 by omega) hn.1⟩
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h.1
      have h2 : 2≤n := by
        by_contra! hr
        exact hn.2 (hR (show n+1≤2 by omega) h.2)
      refine mem_iUnion.mpr ⟨n-2,?_⟩
      change x∈R (n-2+2) \ R (n-2+3)
      rwa [show n-2+2=n by omega,show n-2+3=n+1 by omega]
  rw [he]
  exact rankLevel_finite_or_infinite hR 2

theorem fairFiniteRankLogTwo_nonneg {R : ℕ→Set B} (x : B) :
    0≤fairFiniteRankLogTwo R x := by
  apply tsum_nonneg
  intro n
  by_cases h : x∈fairFiniteRankStratum R n
  · rw [Set.indicator_of_mem h]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤n+2 by omega))) (Real.log_nonneg (by norm_num))
  · simp [h]

theorem fairFiniteRankLogTwo_measurable {R : ℕ→Set B} (hM : ∀ n,MeasurableSet (R n)) :
    Measurable (fairFiniteRankLogTwo R) :=
  Measurable.tsum (fun n=>measurable_const.indicator ((hM _).diff (hM _)))

/-- Countable genuine base-event assembly of the Brier error; the
infinite-rank part is charged only its mass, not a logarithmic price. -/
theorem fairRankUpper_measure_assembly (μ σ : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {R : ℕ→Set B} (hR : Antitone R) (hM : ∀ n,MeasurableSet (R n)) (hOne : μ (R 1)ᶜ=0)
    (θ : Measure B) (hDom : σ≤(2 : ℝ≥0∞) • μ)
    (hForced : σ (R 1 \ R 2)=0)
    (hRank : ∀ m,(σ (fairFiniteRankStratum R m)).toReal/2≤
      8*∫ x in fairFiniteRankStratum R m,min 1 ((Real.log ((m+2:ℕ):ℝ)/Real.log 2)*fairSquareRadius μ θ x) ∂μ) :
    (σ univ).toReal/2≤(μ (⋂ n,R n)).toReal+
      8*∫ x in fairFiniteRankPart R,min 1 (fairFiniteRankLogTwo R x*fairSquareRadius μ θ x) ∂μ := by
  let V := fairFiniteRankPart R
  let U := ⋂ n,R n
  let X := fairFiniteRankStratum R
  let e := fun x=>min 1 (fairFiniteRankLogTwo R x*fairSquareRadius μ θ x)
  have hX (n : ℕ) : MeasurableSet (X n) := (hM _).diff (hM _)
  have hXD : Pairwise (Disjoint on X) := fairFiniteRankStratum_disjoint hR
  have hV : MeasurableSet V := MeasurableSet.iUnion hX
  have hU : MeasurableSet U := MeasurableSet.iInter hM
  have hVU : Disjoint V U := by
    refine Set.disjoint_left.mpr fun x hx hy=>?_
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact hn.2 (mem_iInter.mp hy (n+3))
  have hS1 : σ (R 1)ᶜ=0 := le_antisymm ((hDom _).trans_eq (by rw [Measure.smul_apply,hOne,smul_zero])) bot_le
  have hσ : σ univ=σ V+σ U := by
    rw [←measure_add_measure_compl (hM 1),hS1,add_zero,←measure_inter_add_sdiff (R 1) (hM 2),
      inter_eq_right.mpr (hR (by decide : 1≤2)),hForced,add_zero,
      ←fairFiniteRankPart_join_infinite hR,measure_union hVU hU]
  have hI : Integrable e μ := threshold_real_bounded_integrable _
    (measurable_const.min ((fairFiniteRankLogTwo_measurable hM).mul (fairSquareRadius_measurable μ θ)))
    (fun x=>⟨le_min zero_le_one (mul_nonneg (fairFiniteRankLogTwo_nonneg x)
      (fairSquareRadius_bounds μ θ x).1),min_le_left _ _⟩)
  have hLoc (m : ℕ) : (σ (X m)).toReal≤(∫ x in X m,16*e x ∂μ) := by
    have hm := hRank m
    have hEq :
        (∫ x in X m,min 1 ((Real.log ((m+2:ℕ):ℝ)/Real.log 2)*fairSquareRadius μ θ x) ∂μ)
          =∫ x in X m,e x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (hX m)] with x hx
      exact congrArg (fun l=>min 1 (l*fairSquareRadius μ θ x)) (fairFiniteRankLogTwo_spec hR hx).symm
    rw [hEq] at hm
    rw [integral_const_mul]
    linarith
  have hσV : (σ V).toReal≤16*(∫ x in V,e x ∂μ) := by
    have hsumV : (∑' m,σ (X m))=σ V := (measure_iUnion hXD hX).symm
    have hsumm : Summable (fun m=>(σ (X m)).toReal) := ENNReal.summable_toReal
      (by rw [hsumV]; exact measure_ne_top _ _)
    have ht : HasSum (fun m=>∫ x in X m,16*e x ∂μ) (∫ x in V,16*e x ∂μ) :=
      hasSum_integral_iUnion hX hXD (hI.const_mul 16).integrableOn
    have h := hsumm.tsum_le_tsum hLoc ht.summable
    rw [←ENNReal.tsum_toReal_eq (fun m=>measure_ne_top _ _),hsumV,ht.tsum_eq,integral_const_mul] at h
    exact h
  have hσU : (σ U).toReal≤2*(μ U).toReal := by
    have h0 := hDom U
    rw [Measure.smul_apply,smul_eq_mul] at h0
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) h0
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using h
  change (σ univ).toReal/2≤(μ U).toReal+8*(∫ x in V,e x ∂μ)
  rw [hσ,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  linarith

#print axioms fairRankUpper_measure_assembly
end FairRankMeasureAssembly

section FairIntrinsicGlobalSection
universe us ub uy uo
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ y,IsFiniteMeasure (P y)] [∀ y,IsFiniteMeasure (T y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairRankOne_conull (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    {R : Set B} (hR : ObservationRankLevel P p μ {C | MeasurableSet C} 1 R) :
    μ Rᶜ=0 := by
  by_contra hn
  let y : Y := Classical.choice ‹Nonempty Y›
  let ρ := (P y).restrict (p ⁻¹' Rᶜ)
  have hρ : ρ.map p=μ.restrict Rᶜ := by
    rw [show ρ=(P y).restrict (p ⁻¹' Rᶜ) from rfl,←Measure.restrict_map hp hR.1.compl,hP]
  have hObs : RankObservedOn P p μ {C | MeasurableSet C} Rᶜ 1 := by
    refine ⟨Rᶜ,Subset.rfl,hR.1.compl,bot_lt_iff_ne_bot.mpr hn,fun _=>univ,
      fun _=>MeasurableSet.univ,?_,fun _=>⟨ρ,⟨?_,hρ⟩,?_⟩⟩
    · intro i j hne
      exact (hne (Subsingleton.elim i j)).elim
    · exact (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self
    · simp
  have hh := (hR.2 Rᶜ hR.1.compl).mpr hObs
  rw [compl_inter_self,measure_empty] at hh
  exact (lt_irrefl _ hh)

theorem PositiveSimplexNormalForm.fairRankOne_row (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    {R : ℕ→Set B} (hR : ∀ n,MeasurableSet (R n)) (hAnti : Antitone R)
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1))) (y : Y) :
    (P y).restrict (p ⁻¹' (R 1 \ R 2))=(z.row 0).restrict (p ⁻¹' (R 1 \ R 2)) := by
  obtain ⟨v,hvM,hv,he⟩ := z.fairRankPatch_coefficients hp hP hR hAnti 1 (by decide) y
  have hv1 (x : B) : v x 0=1 := by simpa only [Fintype.sum_unique,Fin.default_eq_zero] using (hv x).2
  rw [he,fairVaryingRowLaw,Fintype.sum_unique]
  simpa [hv1] using (withDensity_one (μ:=(z.row 0).restrict (p ⁻¹' (R 1 \ R 2))))

theorem fairIntrinsicGlobalActualSection (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (D : PositiveBandArrow T P) (F : PositiveBandArrow P T) (E : Measure S→Measure Ω)
    {A : PartialRowRepresentation P T p} (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hFin : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hImg : ∀ u,InMeasureSolidHull P p μ u→CountablyGeneratedAC T (E u))
    (hRec : ∀ u (hu : InMeasureSolidHull P p μ u),@D.map (E u) (hFin _ hu)=u)
    (hFrec : ∀ u [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u),@D.map (F.map u) (F.finite u hu)=u)
    (hDmass : ∀ u [IsFiniteMeasure u],CountablyGeneratedAC T u→D.map u univ=u univ)
    (hZero : E 0=0)
    (hDisAdd : ∀ u v,InMeasureSolidHull P p μ (u+v)→u ⟂ₘ v→E (u+v)=E u+E v)
    (hEd : ∀ u v [IsFiniteMeasure u] [IsFiniteMeasure v]
      (hu : InMeasureSolidHull P p μ u) (hv : InMeasureSolidHull P p μ v),
      letI := hFin u hu
      letI := hFin v hv
      ((E u).toSignedMeasure-(E v).toSignedMeasure).totalVariation univ
        = (u.toSignedMeasure-v.toSignedMeasure).totalVariation univ)
    (hFd : ∀ u v [IsFiniteMeasure u] [IsFiniteMeasure v]
      (hu : CountablyGeneratedAC P u) (hv : CountablyGeneratedAC P v),
      letI := F.finite u hu
      letI := F.finite v hv
      ((F.map u).toSignedMeasure-(F.map v).toSignedMeasure).totalVariation univ
        = (u.toSignedMeasure-v.toSignedMeasure).totalVariation univ)
    (hECut : ∀ u (hu : InMeasureSolidHull P p μ u) (W : Set B),MeasurableSet W →
      letI := hFin u hu
      E (u.restrict (p ⁻¹' W))=finiteBandPart (partialRowBandImage A (sourceEventFamily P (p ⁻¹' W))) (E u))
    (θ : Measure B) [IsFiniteMeasure θ] (hθ : θ≤μ)
    (hProper : ∀ X₀ : Set B,MeasurableSet X₀→
      ∀ a d : Measure S, ∀ ha : PartialAvailableRow P p μ X₀ a,
      PartialAvailableRow P p μ X₀ d→a ⟂ₘ d→∀ (t : ℝ) (ht : t∈Icc (0:ℝ) 1),
      let hHull : InMeasureSolidHull P p μ a := ⟨ha.1,ha.2.le.trans Measure.restrict_le_self⟩
      let tA := ENNReal.ofReal t • a
      let htA := hHull.downward hp (fairENNRealScale_le t ht.2 a)
      let u := fairEncodedSignedLaw T E tA (hFin _ htA) (hImg _ htA)
      let v := fairEncodedSignedLaw T E a (hFin _ hHull) (hImg _ hHull)
      let σ := fairDecodedVariation D p (u-t • v)
      ∀ W⊆X₀,MeasurableSet W → (σ W).toReal^2≤16*(μ W).toReal*(θ W).toReal)
    {R : ℕ→Set B} (hR : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (hAnti : Antitone R)
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (hAgree : ∀ j B₀,MeasurableSet B₀ →
      letI := z.row_finite hp j
      F.map ((z.row j).restrict (p ⁻¹' B₀))=E ((z.row j).restrict (p ⁻¹' B₀)))
    (y : Y) :
    letI := hFin (P y) (⟨CountablyGeneratedAC.generator P y,(hP y).le⟩ : InMeasureSolidHull P p μ (P y))
    letI := F.finite (P y) (CountablyGeneratedAC.generator P y)
    (((E (P y)).toSignedMeasure-(F.map (P y)).toSignedMeasure).totalVariation univ).toReal/2≤
      (μ (⋂ n,R n)).toReal+8* ∫ x in fairFiniteRankPart R,min 1 (fairFiniteRankLogTwo R x*fairSquareRadius μ θ x) ∂μ := by
  let u := P y
  have hu : InMeasureSolidHull P p μ u := ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩
  letI : IsFiniteMeasure (E u) := hFin _ hu
  letI : IsFiniteMeasure (F.map u) := F.finite _ hu.1
  let a := fairEncodedSignedLaw T E u (hFin _ hu) (hImg _ hu)
  let b : signedGeneratedBand T := ⟨(F.map u).toSignedMeasure,signed_toSignedMeasure_mem T _ (F.mem _ hu.1)⟩
  let z0 := a-b
  let σ := fairDecodedVariation D p z0
  letI : IsFiniteMeasure σ := fairDecodedVariation_finite D p z0
  have hDom : σ≤(2 : ℝ≥0∞) • μ := by
    have h := fairDecodedVariation_difference_le D hp (E u) (F.map u) (hImg _ hu) (F.mem _ hu.1)
    change σ ≤ (D.map (E u)).map p+(D.map (F.map u)).map p at h
    rw [hRec _ hu,hFrec _ hu.1,hP,←two_smul ℝ≥0∞] at h
    exact h
  have hLocal (W : Set B) (hW : MeasurableSet W) :=
    fairGlobalSignedDifference_local_actual hp D F hA hDmass hFrec E hFin hImg hECut u hu hW
  have hBase : (∀ n,MeasurableSet (R n)) := fun n=>(hR n).1
  have hForced : σ (R 1 \ R 2)=0 := by
    let X := R 1 \ R 2
    have hX : MeasurableSet X := (hR 1).1.diff (hR 2).1
    let w := u.restrict (p ⁻¹' X)
    have hw := hu.downward hp (Measure.restrict_le_self (s:=p ⁻¹' X))
    letI : IsFiniteMeasure (E w) := hFin _ hw
    letI : IsFiniteMeasure (F.map w) := F.finite _ hw.1
    have he : w=(z.row 0).restrict (p ⁻¹' X) := z.fairRankOne_row hp hP hBase hAnti y
    haveI := z.row_finite hp 0
    have hEf : E w=F.map w :=
      (congrArg E he).trans ((hAgree 0 X hX).symm.trans (F.fair_map_congr he.symm))
    have hf := finite_signed_conversion_congr hEf
    have hl : σ X=((E w).toSignedMeasure-(F.map w).toSignedMeasure).totalVariation univ := hLocal X hX
    rw [hf,sub_self,SignedMeasure.totalVariation_zero] at hl
    exact hl
  have hLocalN (m : ℕ) :
      (σ (fairFiniteRankStratum R m)).toReal/2≤
        8*∫ x in fairFiniteRankStratum R m,min 1 ((Real.log ((m+2:ℕ):ℝ)/Real.log 2)*fairSquareRadius μ θ x) ∂μ := by
    let X := fairFiniteRankStratum R m
    have hX : MeasurableSet X := (hR _).1.diff (hR _).1
    let w := u.restrict (p ⁻¹' X)
    have hw := hu.downward hp (Measure.restrict_le_self (s:=p ⁻¹' X))
    letI : IsFiniteMeasure (E w) := hFin _ hw
    letI : IsFiniteMeasure (F.map w) := F.finite _ hw.1
    have he : σ X=((E w).toSignedMeasure-(F.map w).toSignedMeasure).totalVariation univ := hLocal X hX
    rw [he]
    exact fairIntrinsicRank_section_bound hp hP D F E hFin hImg hRec hFrec hDmass hZero hDisAdd hEd hFd
      θ hθ hProper hBase hAnti z hAgree y (m+2) (by omega)
  have hI := fairRankUpper_measure_assembly μ σ hAnti hBase (fairRankOne_conull hp hP (hR 1))
    θ hDom hForced hLocalN
  have hEq : σ univ=z0.val.totalVariation univ := by
    change ((D.map z0.val.totalVariation).map p) univ=_
    rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ,
      hDmass _ ((signedGeneratedBand_mem_iff T z0.val).mp z0.property)]
  rw [hEq] at hI
  exact hI

#print axioms fairIntrinsicGlobalActualSection
end FairIntrinsicGlobalSection

section FairSectionPrescribedBaseAgreement
open InvariantsAndUniversality.StatisticalExperiments
universe us ub uy uo
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ y,IsFiniteMeasure (P y)] [∀ y,IsFiniteMeasure (T y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 720000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairUnmarkedSection_agrees_on_prescribed_base
    (hp : Measurable p) (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set B} (hR : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (h₂ : μ (R 2)ᶜ=0) (hMass : ∀ y,T y univ=P y univ)
    (hT : ∀ y z,overlapDistance (T y) (T z)=overlapDistance (P y) (P z))
    {D : PositiveBandArrow T P} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp μ T D.map D.toSignedLinear E)
    {S₀ : Set (SupportedPartialRow (measurablePullbackBase hp) P univ)}
    {I : (u : Measure S) → [IsFiniteMeasure u] → Measure Ω}
    (hI : OriginalPositiveSectionSpec (measurablePullbackBase hp) P T S₀ D.map I)
    (r : SupportedPartialRow (measurablePullbackBase hp) P univ) (hr : r∈S₀)
    {W : Set B} (hW : MeasurableSet W) :
    I ((sourcePartial (measurablePullbackBase hp) P r).restrict (p ⁻¹' W)) =
      E ((sourcePartial (measurablePullbackBase hp) P r).restrict (p ⁻¹' W)) := by
  let b := measurablePullbackBase hp
  let A := p ⁻¹' W
  have hA : MeasurableSet[b.sigma] A :=
    MeasurableSpace.measurableSet_comap.mpr ⟨W,hW,rfl⟩
  have hM : MeasurableSet A := hp hW
  let hF := generatedComplete_implies_paste P hp μ hP hFull
  let hC := complementaryCutSingular_of_isometry hF T hT
  let hS := singularRowsOnCuts_of_rank_two hp hFull hP hR h₂
  let hm := cutMassReadout_of_branching_isometry hF T hT hMass (measurablePullbackBase_common_marginal hp μ hP) hS
  let hw := eventOverlapWitness_of_ACCompleteLiftFamily P hp μ hP (hFull.acComplete hp)
  have hFam : eventBandReadoutFamily b P T A=eventBandGenerators b P T A :=
    funext fun r=>recoveredBandProjection_eq (cutChanges P T r.patch) (T r.row)
  have hCongr (u v : Measure Ω) [IsFiniteMeasure u] [IsFiniteMeasure v] (h : u=v) :
      finiteBandPart (eventBandGenerators b P T A) u=finiteBandPart (eventBandGenerators b P T A) v := by
    subst v
    rfl
  rw [hI.prescribedIndicators r hr hM,hFam,recoveredBandProjection_eq,
    hCongr _ _ (recoveredBandProjection_eq (cutChanges P T r.patch) (T r.row)),
    originalEventBand_eq_baseCut hF hC hT hm hMass hw hA,
    recoveredCut_intersection hF T hC hA r.measurablePatch]
  change finiteBandPart (cutChanges P T (A∩r.patch)) (T r.row)=E (((P r.row).restrict r.patch).restrict A)
  rw [Measure.restrict_restrict hM,hE.partialRow r.row (hA.inter r.measurablePatch),recoveredBandProjection_eq]

theorem fairMarkedIntrinsicBase_projection (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    {D : PositiveBandArrow T P} (hD : MarkedGlobalPositiveDecoderSpec P T p q D.map)
    {A : PartialRowRepresentation P T p}
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (a : Measure Ω) [IsFiniteMeasure a] (ha : CountablyGeneratedAC T a)
    {W : Set B} (hW : MeasurableSet W) :
    finiteBandPart (partialRowBandImage A (sourceEventFamily P (p ⁻¹' W))) a = a.restrict (q ⁻¹' W) := by
  let C := p ⁻¹' W
  let F := partialRowBandImage A (sourceEventFamily P C)
  let v := finiteBandPart F a
  have hv_le : v≤a := finiteBandPart_le _ _
  letI : IsFiniteMeasure v := isFiniteMeasure_of_le _ hv_le
  letI : IsFiniteMeasure (D.map a) := D.finite _ ha
  have hv := ha.mono hv_le
  have hI : D.map v=(D.map a).restrict C := by
    have h := hA.intertwine (sourceEventFamily P C) a ha
    exact h.trans (sourceEventFamily_projection (D.mem a ha) (hp hW))
  have he : v.map q=(a.map q).restrict W := by
    rw [←hD.base v hv,hI,←Measure.restrict_map hp hW,hD.base a ha]
  have hSupport : v.restrict (q ⁻¹' W)=v := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_iff.mpr
    change v (q ⁻¹' W)ᶜ=0
    rw [←preimage_compl,←Measure.map_apply hq hW.compl,he,Measure.restrict_apply hW.compl,compl_inter_self,measure_empty]
  refine Measure.eq_of_le_of_measure_univ_eq ?_ ?_
  · change v≤a.restrict (q ⁻¹' W)
    nth_rw 1 [← hSupport]
    exact Measure.restrict_mono_measure hv_le _
  · change v univ=(a.restrict (q ⁻¹' W)) univ
    rw [Measure.restrict_apply_univ,←Measure.map_apply hq hW]
    have hu := congrArg (fun μ : Measure B=>μ univ) he
    simpa only [Measure.map_apply hq MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] using hu

#print axioms fairUnmarkedSection_agrees_on_prescribed_base
#print axioms fairMarkedIntrinsicBase_projection
theorem fairMarkedSection_agrees_on_prescribed_base
    (hp : Measurable p) {q : Ω→B} (hq : Measurable q) (hP : ∀ y,(P y).map p=μ)
    {D : PositiveBandArrow T P} {E} {A : PartialRowRepresentation P T p}
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D.map)
    (hE : MarkedGlobalNonlinearSpec P T p q μ D.map E)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    {S₀ : Set (SupportedPartialRow (measurablePullbackBase hp) P univ)}
    {I : (u : Measure S) → [IsFiniteMeasure u] → Measure Ω}
    (hI : ∀ r∈S₀, ∀ (B₀ : Set B),MeasurableSet B₀ → p ⁻¹' B₀=r.patch →
      ∀ (C : Set S),MeasurableSet C →
      I ((sourcePartial (measurablePullbackBase hp) P r).restrict C)=
        finiteBandPart (partialRowBandImage A (sourceEventFamily P C)) ((T r.row).restrict (q ⁻¹' B₀)))
    (r : SupportedPartialRow (measurablePullbackBase hp) P univ) (hr : r∈S₀)
    {B₀ : Set B} (hB : MeasurableSet B₀) (hB' : p ⁻¹' B₀=r.patch)
    {W : Set B} (hW : MeasurableSet W) :
    I ((sourcePartial (measurablePullbackBase hp) P r).restrict (p ⁻¹' W)) =
      E ((sourcePartial (measurablePullbackBase hp) P r).restrict (p ⁻¹' W)) := by
  let u := (T r.row).restrict (q ⁻¹' B₀)
  have hu : CountablyGeneratedAC T u := (CountablyGeneratedAC.generator T r.row).mono Measure.restrict_le_self
  rw [hI r hr B₀ hB hB' _ (hp hW),fairMarkedIntrinsicBase_projection hp hq hD hA u hu hW]
  have hR : InMeasureSolidHull P p μ (P r.row) := ⟨CountablyGeneratedAC.generator P r.row,(hP r.row).le⟩
  change u.restrict (q ⁻¹' W)=E (((P r.row).restrict r.patch).restrict (p ⁻¹' W))
  rw [←hB',marked_nonlinear_base_cut hp hq hE (hR.downward hp Measure.restrict_le_self) hW,
    marked_nonlinear_base_cut hp hq hE hR hB,hE.row]
#print axioms fairMarkedSection_agrees_on_prescribed_base

end FairSectionPrescribedBaseAgreement

section FairUnmarkedGlobalUpper
universe us ub uy uo
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ y,IsFiniteMeasure (P y)] [∀ y,IsFiniteMeasure (T y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 950000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open InvariantsAndUniversality.StatisticalExperiments

theorem fairCoinUnmarked_upper_actual (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set B} (hR : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (hAnti : Antitone R) (h₂ : μ (R 2)ᶜ=0)
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (hM : ∀ y,T y univ=P y univ)
    (hT : ∀ y j,overlapDistance (T y) (T j)=overlapDistance (P y) (P j))
    (ε : ℝ) (hε : ∀ i j,fairBinaryRisk (P i) (P j)-fairBinaryRisk (T i) (T j)≤ε) :
    ∃ (D : PositiveBandArrow T P) (S₀ : Set (SupportedPartialRow (measurablePullbackBase hp) P univ))
      (I : (u : Measure S) → [IsFiniteMeasure u] → Measure Ω)
      (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
      (hI : OriginalPositiveSectionSpec (measurablePullbackBase hp) P T S₀ D.map I)
      (SI : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand T),
      OriginalSignedSectionSpec hD hI D.toSignedLinear SI ∧
      ∃ θ : Measure B, θ≤μ ∧ (θ univ).toReal≤ε ∧
        ∀ y,letI := hI.finite (P y) (CountablyGeneratedAC.generator P y)
          (((T y).toSignedMeasure-(I (P y)).toSignedMeasure).totalVariation univ).toReal/2≤
            (μ (⋂ n,R n)).toReal+8*∫ x in fairFiniteRankPart R,
              min 1 (fairFiniteRankLogTwo R x*fairSquareRadius μ θ x) ∂μ := by
  let L := ⋃ n,R n \ R (n+1)
  let G (j : ℕ) := L ∩ R (j+1)
  have hG (j : ℕ) : MeasurableSet (G j) :=
    (MeasurableSet.iUnion (fun n=>(hR n).1.diff (hR (n+1)).1)).inter (hR _).1
  obtain ⟨r,hr,he,hNZ,hSing⟩ := z.fairPrescribeAllRows hp hP hFull hG
  let S₀ := {s | ∃ j,z.row j≠0 ∧ s=r j}
  obtain ⟨D,A,E,hD,_,hA,hSD,hUnique,hE,hSection⟩ :=
    metricDecodingUnmarked.{us,uo,ub,uy,uy,uy} P T hp μ hP hFull hR h₂ hM hT
  obtain ⟨I,hD',hI,SI,hSI⟩ := hSection S₀ hNZ hSing
  let F : PositiveBandArrow P T := ⟨I,hI.finite,hI.image,hI.add,hI.smul⟩
  have hFr (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u) :
      @D.map (F.map u) (F.finite u hu)=u := hI.recover u hu
  have hFd (u v : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure v]
      (hu : CountablyGeneratedAC P u) (hv : CountablyGeneratedAC P v) :
      letI := F.finite u hu
      letI := F.finite v hv
      ((F.map u).toSignedMeasure-(F.map v).toSignedMeasure).totalVariation univ
        = (u.toSignedMeasure-v.toSignedMeasure).totalVariation univ := by
    have h := hSI.sectionTVDistance ⟨u.toSignedMeasure,signed_toSignedMeasure_mem _ _ hu⟩
      ⟨v.toSignedMeasure,signed_toSignedMeasure_mem _ _ hv⟩
    rw [hSI.sectionPositive u hu,hSI.sectionPositive v hv] at h
    exact h
  obtain ⟨θ,hθ,hBudget,hGains⟩ := unmarked_fairEncoder_globalGain P T hp hP hFull hD hA hE ε hε
  letI : IsFiniteMeasure θ := isFiniteMeasure_of_le _ hθ
  have hE0 : E 0=0 := Measure.measure_univ_eq_zero.mp (hE.mass 0 solidHull_zero)
  have hAgree (j : ℕ) (W : Set B) (hW : MeasurableSet W) :
      letI := z.row_finite hp j
      F.map ((z.row j).restrict (p ⁻¹' W))=E ((z.row j).restrict (p ⁻¹' W)) := by
    letI := z.row_finite hp j
    by_cases hj : z.row j=0
    · have hZ : (z.row j).restrict (p ⁻¹' W)=0 := by rw [hj,Measure.restrict_zero]
      rw [F.fair_map_congr hZ,F.zero,hZ,hE0]
    · have h := fairUnmarkedSection_agrees_on_prescribed_base hp hP hFull hR h₂ hM hT hD' hE
        hI (r j) (⟨j,hj,rfl⟩ : r j∈S₀) hW
      let a := (sourcePartial (measurablePullbackBase hp) P (r j)).restrict (p ⁻¹' W)
      let b := (z.row j).restrict (p ⁻¹' W)
      have heq : a=b := congrArg (fun ν : Measure S=>ν.restrict (p ⁻¹' W)) (he j)
      change F.map a=E a at h
      rw [F.fair_map_congr heq,heq] at h
      exact h
  refine ⟨D,S₀,I,hD',hI,SI,hSI,θ,hθ,hBudget,?_⟩
  intro y
  have h := fairIntrinsicGlobalActualSection hp hP D F E hA hE.finite hE.image hE.recover hFr hD'.imageMass
    hE0 (fun u v hu hDis=>unmarked_nonlinear_disjoint_add hp hE hu hDis) hE.distance hFd
    (fun u hu W hW=>unmarked_nonlinear_original_event_cut hp hD' hA hE hu (hp hW))
    θ hθ
    (fun X₀ hX₀ a d ha hd hDis t ht=>
      fairUnmarkedActualProperScale hp hP hFull hD' hA hE θ hGains hX₀ ha hd hDis t ht)
    hR hAnti z hAgree y
  letI := hE.finite (P y) (show InMeasureSolidHull P p μ (P y) from
    ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩)
  have heE : (E (P y)).toSignedMeasure=(T y).toSignedMeasure :=
    finite_signed_conversion_congr (hE.row y)
  rw [heE] at h
  exact h

#print axioms fairCoinUnmarked_upper_actual
end FairUnmarkedGlobalUpper

section FairMarkedGlobalUpper
universe us ub uy uo
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type uo}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ y,IsFiniteMeasure (P y)] [∀ y,IsFiniteMeasure (T y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 1050000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open InvariantsAndUniversality.StatisticalExperiments

theorem fairCoinMarked_upper_actual (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) (hQ : ∀ y,(T y).map q=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hMarked : MarkedBasePasting P T p q)
    {R : ℕ→Set B} (hR : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (hAnti : Antitone R)
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (hT : ∀ y j,overlapDistance (T y) (T j)=overlapDistance (P y) (P j))
    (ε : ℝ) (hε : ∀ i j,fairBinaryRisk (P i) (P j)-fairBinaryRisk (T i) (T j)≤ε) :
    ∃ (D : MarkedBandPositiveDecoder P T p q)
      (I : (u : Measure S) → [IsFiniteMeasure u] → Measure Ω)
      (hD : MarkedGlobalPositiveDecoderSpec P T p q D.toArrow.map)
      (hI : MarkedGlobalLinearSectionSpec P T p q D.toArrow.map I)
      (SI : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand T),
      MarkedGlobalSignedSectionSpec hp hq hD hI SI ∧ SignedBandMapBase SI p q ∧
      ∃ θ : Measure B, θ≤μ ∧ (θ univ).toReal≤ε ∧
        ∀ y,letI := hI.finite (P y) (CountablyGeneratedAC.generator P y)
          (((T y).toSignedMeasure-(I (P y)).toSignedMeasure).totalVariation univ).toReal/2≤
            (μ (⋂ n,R n)).toReal+8*∫ x in fairFiniteRankPart R,
              min 1 (fairFiniteRankLogTwo R x*fairSquareRadius μ θ x) ∂μ := by
  let L := ⋃ n,R n \ R (n+1)
  let G (j : ℕ) := L ∩ R (j+1)
  have hG (j : ℕ) : MeasurableSet (G j) :=
    (MeasurableSet.iUnion (fun n=>(hR n).1.diff (hR (n+1)).1)).inter (hR _).1
  obtain ⟨r,hr,he,hNZ,hSing⟩ := z.fairPrescribeAllRows hp hP hFull hG
  let S₀ := {s | ∃ j,z.row j≠0 ∧ s=r j}
  obtain ⟨D₀,A,E,y₀,hD,hE,_,hA,hSD,hUnique,hS,hPres,hSection⟩ :=
    metricDecodingMarked.{us,uo,ub,uy,uy,uy} P T hp hq μ hP hQ hFull hMarked hT
  let D := D₀.toArrow
  obtain ⟨I,hI,SI,hSI,hSBase,hCuts⟩ := hSection S₀ hNZ hSing
  let F := hI.toPositiveArrow
  have hFr (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u) :
      @D.map (F.map u) (F.finite u hu)=u := hI.recover u hu
  have hFd (u v : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure v]
      (hu : CountablyGeneratedAC P u) (hv : CountablyGeneratedAC P v) :
      letI := F.finite u hu
      letI := F.finite v hv
      ((F.map u).toSignedMeasure-(F.map v).toSignedMeasure).totalVariation univ
        = (u.toSignedMeasure-v.toSignedMeasure).totalVariation univ := by
    have h := hSI.variation ⟨u.toSignedMeasure,signed_toSignedMeasure_mem _ _ hu⟩
      ⟨v.toSignedMeasure,signed_toSignedMeasure_mem _ _ hv⟩
    rw [hSI.positive u hu,hSI.positive v hv] at h
    exact h
  obtain ⟨θ,hθ,hBudget,hGains⟩ := marked_fairEncoder_globalGain P T hp hq hP hFull hD hE ε hε
  letI : IsFiniteMeasure θ := isFiniteMeasure_of_le _ hθ
  have hE0 : E 0=0 := by
    apply Measure.measure_univ_eq_zero.mp
    have h := congrArg (fun a : Measure B=>a univ) (hE.base 0 solidHull_zero)
    simpa only [Measure.map_apply hp MeasurableSet.univ,Measure.map_apply hq MeasurableSet.univ,
      preimage_univ,Measure.coe_zero,Pi.zero_apply] using h
  have hAgree (j : ℕ) (W : Set B) (hW : MeasurableSet W) :
      letI := z.row_finite hp j
      F.map ((z.row j).restrict (p ⁻¹' W))=E ((z.row j).restrict (p ⁻¹' W)) := by
    letI := z.row_finite hp j
    by_cases hj : z.row j=0
    · have hZ : (z.row j).restrict (p ⁻¹' W)=0 := by rw [hj,Measure.restrict_zero]
      rw [F.fair_map_congr hZ,F.zero,hZ,hE0]
    · have h := fairMarkedSection_agrees_on_prescribed_base hp hq hP hD hE hA
        hCuts (r j) (⟨j,hj,rfl⟩ : r j∈S₀) (hG j) (hr j).symm hW
      let a := (sourcePartial (measurablePullbackBase hp) P (r j)).restrict (p ⁻¹' W)
      let b := (z.row j).restrict (p ⁻¹' W)
      have heq : a=b := congrArg (fun ν : Measure S=>ν.restrict (p ⁻¹' W)) (he j)
      change F.map a=E a at h
      rw [F.fair_map_congr heq,heq] at h
      exact h
  refine ⟨D₀,I,hD,hI,SI,hSI,hSBase,θ,hθ,hBudget,?_⟩
  intro y
  have h := fairIntrinsicGlobalActualSection hp hP D F E hA hE.finite hE.mem hE.recover hFr (hD.mass hp hq)
    hE0 (fun u v hu hDis=>marked_nonlinear_disjoint_add hp hq hE hu hDis) hE.distance hFd
    (fun u hu W hW=>by
      letI := hE.finite u hu
      exact (marked_nonlinear_base_cut hp hq hE hu hW).trans
        (fairMarkedIntrinsicBase_projection hp hq hD hA (E u) (hE.mem _ hu) hW).symm)
    θ hθ
    (fun X₀ hX₀ a d ha hd hDis t ht=>
      fairMarkedActualProperScale hp hq hP hFull hD hE θ hGains hX₀ ha hd hDis t ht)
    hR hAnti z hAgree y
  letI := hE.finite (P y) (show InMeasureSolidHull P p μ (P y) from ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩)
  have heE : (E (P y)).toSignedMeasure=(T y).toSignedMeasure := finite_signed_conversion_congr (hE.row y)
  rw [heE] at h
  exact h

#print axioms fairCoinMarked_upper_actual
end FairMarkedGlobalUpper

end
end InvariantsAndUniversality.MeasureGeometry
