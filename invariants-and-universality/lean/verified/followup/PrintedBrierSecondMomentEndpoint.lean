module
public import PrintedOneFairCoinExact
import all PrintedOneFairCoinExact
import all FairBinaryGlobalSectionUpper
public import Mathlib.MeasureTheory.Function.L2Space

public section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
section QuadraticMomentRates
universe ux
variable {X : Type ux} [MeasurableSpace X]
variable (ν : Measure X) [IsFiniteMeasure ν]
variable (r : X→ℝ) (hr : Measurable r) (hr0 : ∀ x,0≤r x)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1400000

def RateAtZero (f : ℝ→ℝ) (g : ℝ→ℝ) : Prop :=
  ∃ C : ℝ,0<C ∧ ∃ δ : ℝ,0<δ ∧ ∀ ε∈Ioo (0:ℝ) δ,f ε≤C*g ε

def LittleRateAtZero (f : ℝ→ℝ) (g : ℝ→ℝ) : Prop :=
  ∀ C : ℝ,0<C → ∃ δ : ℝ,0<δ ∧ ∀ ε∈Ioo (0:ℝ) δ,f ε≤C*g ε

theorem nonnegative_rate_iff_bigO (f g : ℝ→ℝ)
    (hf : ∀ ε>0,0≤f ε) (hg : ∀ ε>0,0≤g ε) :
    RateAtZero f g ↔ Asymptotics.IsBigO (𝓝[>] (0:ℝ)) f g := by
  rw [Asymptotics.isBigO_iff]
  constructor
  · rintro ⟨C,hC,δ,hδ,h⟩
    refine ⟨C,?_⟩
    have he : ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioo 0 δ :=
      mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ,hδ,Subset.rfl⟩
    filter_upwards [he] with x hx
    simpa only [Real.norm_of_nonneg (hf x hx.1),Real.norm_of_nonneg (hg x hx.1)] using h x hx
  · rintro ⟨C,hC⟩
    obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hC
    refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),δ,hδ,?_⟩
    intro ε hε
    have he := h hε
    exact (by simpa only [mem_ofPred_eq,Real.norm_of_nonneg (hf ε hε.1),
      Real.norm_of_nonneg (hg ε hε.1)] using he :
      f ε≤C*g ε).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg ε hε.1))

theorem nonnegative_littleRate_iff_littleO (f g : ℝ→ℝ)
    (hf : ∀ ε>0,0≤f ε) (hg : ∀ ε>0,0≤g ε) :
    LittleRateAtZero f g ↔ Asymptotics.IsLittleO (𝓝[>] (0:ℝ)) f g := by
  rw [Asymptotics.isLittleO_iff]
  constructor
  · intro h C hC
    obtain ⟨δ,hδ,hb⟩ := h C hC
    have he : ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioo 0 δ :=
      mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ,hδ,Subset.rfl⟩
    filter_upwards [he] with x hx
    simpa only [Real.norm_of_nonneg (hf x hx.1),Real.norm_of_nonneg (hg x hx.1)] using hb x hx
  · intro h C hC
    obtain ⟨δ,hδ,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h hC)
    refine ⟨δ,hδ,fun ε hε=>?_⟩
    simpa only [mem_ofPred_eq,Real.norm_of_nonneg (hf ε hε.1),
      Real.norm_of_nonneg (hg ε hε.1)] using hb hε

def quadraticRankTrunc (t : ℝ) (x : X) : ℝ :=
  ({x : X | r x≤t}).indicator r x

def quadraticRankSecond (t : ℝ) : ℝ := ∫ x,(quadraticRankTrunc r t x)^2 ∂ν

def quadraticRankTail (t : ℝ) : ℝ := ν.real {x | t≤r x}

include hr0 in
theorem quadraticRankTrunc_bounds (t : ℝ) (ht : 0≤t) (x : X) :
    quadraticRankTrunc r t x∈Icc (0:ℝ) t := by
  by_cases hx : r x≤t
  · simpa [quadraticRankTrunc,hx] using (show r x∈Icc (0:ℝ) t from ⟨hr0 x,hx⟩)
  · simp [quadraticRankTrunc,hx,ht]

include hr in
theorem quadraticRankTrunc_measurable (t : ℝ) : Measurable (quadraticRankTrunc r t) :=
  hr.indicator (measurableSet_le hr measurable_const)

include hr hr0 in
theorem quadraticRankTrunc_sq_integrable (t : ℝ) (ht : 0≤t) :
    Integrable (fun x=>(quadraticRankTrunc r t x)^2) ν := by
  apply (integrable_const (t^2)).mono'
    ((quadraticRankTrunc_measurable r hr t).pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun x=>by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (quadraticRankTrunc_bounds r hr0 t ht x).1
      (quadraticRankTrunc_bounds r hr0 t ht x).2 2

theorem quadraticRankSecond_nonneg (t : ℝ) :
    0≤quadraticRankSecond ν r t := integral_nonneg (fun _=>sq_nonneg _)

theorem quadraticRankTail_nonneg (t : ℝ) : 0≤quadraticRankTail ν r t := ENNReal.toReal_nonneg

theorem quadraticRankTail_le_mass (t : ℝ) : quadraticRankTail ν r t≤ν.real univ := by
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))

theorem quadraticRank_CS (a b : X→ℝ) (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ x,0≤a x) (hb0 : ∀ x,0≤b x)
    (ha2 : Integrable (fun x=>(a x)^2) ν) (hb2 : Integrable (fun x=>(b x)^2) ν) :
    (∫ x,a x*b x ∂ν)≤Real.sqrt (∫ x,(a x)^2 ∂ν)*Real.sqrt (∫ x,(b x)^2 ∂ν) := by
  have h₂ : (2:ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hA := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr ha2
  have hB := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mpr hb2
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=ν) h₂
    (ae_of_all _ ha0) (ae_of_all _ hb0)
    (by simpa using hA) (by simpa using hB)
  simpa only [Real.rpow_two,←Real.sqrt_eq_rpow] using h

theorem quadraticRankMul_integrable (a b : X→ℝ) (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ x,0≤a x) (hb0 : ∀ x,0≤b x)
    (ha2 : Integrable (fun x=>(a x)^2) ν) (hb2 : Integrable (fun x=>(b x)^2) ν) :
    Integrable (fun x=>a x*b x) ν := by
  apply (ha2.add hb2).mono' (ha.mul hb).aestronglyMeasurable
  exact ae_of_all _ fun x=>by
    change ‖a x*b x‖≤(a x)^2+(b x)^2
    rw [Real.norm_of_nonneg (mul_nonneg (ha0 x) (hb0 x))]
    nlinarith [sq_nonneg (a x-b x),mul_nonneg (ha0 x) (hb0 x)]

include hr hr0 in
theorem quadraticRank_budget_upper (ε : ℝ) (hε : 0≤ε) {s : X→ℝ}
    (hs : Measurable s) (hs0 : ∀ x,0≤s x) (hs2 : Integrable (fun x=>(s x)^2) ν)
    (A : Set X) (hA : MeasurableSet A) (hPoint : ∀ x ∉ A, r x≤s x) :
    quadraticRankAllocation ν r ε≤
      Real.sqrt (∫ x,(s x)^2 ∂ν)*Real.sqrt ε+ν.real A := by
  apply csSup_le ⟨0,zero_mem_quadraticAllocationSet ν r hε⟩
  rintro w ⟨d,hd,hD,hb,rfl⟩
  have h2 : Integrable (fun x=>(d x)^2) ν :=
    threshold_real_bounded_integrable _ (hd.pow_const 2)
      (fun x=>⟨sq_nonneg _,pow_le_one₀ (hD x).1 (hD x).2⟩)
  have hMul := quadraticRankMul_integrable ν s d hs hd hs0 (fun x=>(hD x).1) hs2 h2
  have hInd : Integrable (A.indicator (fun _=> (1:ℝ))) ν := (integrable_const _).indicator hA
  have hL : Integrable (fun x=>min 1 (r x*d x)) ν :=
    threshold_real_bounded_integrable _ (measurable_const.min (hr.mul hd))
      (fun x=>⟨le_min zero_le_one (mul_nonneg (hr0 x) (hD x).1),min_le_left _ _⟩)
  have h := integral_mono hL (hMul.add hInd) (fun x=>by
    change min 1 (r x*d x)≤s x*d x+A.indicator (fun _=>(1:ℝ)) x
    by_cases hx : x∈A
    · rw [Set.indicator_of_mem hx]
      exact (min_le_left _ _).trans (by linarith [mul_nonneg (hs0 x) (hD x).1])
    · rw [Set.indicator_of_notMem hx,add_zero]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (hPoint x hx) (hD x).1))
  change (∫ x,min 1 (r x*d x) ∂ν)≤∫ x,s x*d x+A.indicator (fun _=>(1:ℝ)) x ∂ν at h
  rw [integral_add hMul hInd,integral_indicator hA,integral_const,
    measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_one] at h
  exact h.trans (add_le_add ((quadraticRank_CS ν s d hs hd hs0 (fun x=>(hD x).1) hs2 h2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _))) le_rfl)

include hr hr0 in
theorem quadraticRank_global_second_upper (ε : ℝ) (hε : 0≤ε)
    (h2 : Integrable (fun x=>(r x)^2) ν) :
    quadraticRankAllocation ν r ε≤Real.sqrt (∫ x,(r x)^2 ∂ν)*Real.sqrt ε := by
  simpa using quadraticRank_budget_upper ν r hr hr0 ε hε hr hr0 h2 ∅ MeasurableSet.empty (fun _ _=>le_rfl)

include hr hr0 in
theorem quadraticRank_truncated_second_upper (ε : ℝ) (hε : 0≤ε) (t : ℝ) (ht : 0≤t) :
    quadraticRankAllocation ν r ε≤Real.sqrt (quadraticRankSecond ν r t)*Real.sqrt ε+
      quadraticRankTail ν r t := by
  apply quadraticRank_budget_upper ν r hr hr0 ε hε (quadraticRankTrunc_measurable r hr t)
    (fun x=>(quadraticRankTrunc_bounds r hr0 t ht x).1) (quadraticRankTrunc_sq_integrable ν r hr hr0 t ht)
    {x | t≤r x} (measurableSet_le measurable_const hr)
  intro x hx
  have hh : r x≤t := (lt_of_not_ge hx).le
  simp [quadraticRankTrunc,hh]

#print axioms quadraticRank_global_second_upper
#print axioms quadraticRank_truncated_second_upper
include hr hr0 in
theorem quadraticRank_trunc_second_lower (t c : ℝ) (ht : 0≤t) (hc : 0≤c)
    (hct : c*t≤1) (hct2 : c*t^2≤1) :
    c*quadraticRankSecond ν r t≤
      quadraticRankAllocation ν r (c^2*quadraticRankSecond ν r t) := by
  let f := quadraticRankTrunc r t
  let d (x : X) := c*f x
  have hf := quadraticRankTrunc_measurable r hr t
  have hd : Measurable d := measurable_const.mul hf
  have hD (x : X) : d x∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hc (quadraticRankTrunc_bounds r hr0 t ht x).1,
      (mul_le_mul_of_nonneg_left (quadraticRankTrunc_bounds r hr0 t ht x).2 hc).trans hct⟩
  have hB : (∫ x,(d x)^2 ∂ν)=c^2*quadraticRankSecond ν r t := by
    unfold quadraticRankSecond
    rw [←integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x=>mul_pow c (f x) 2)
  have hV : (∫ x,min 1 (r x*d x) ∂ν)=c*quadraticRankSecond ν r t := by
    unfold quadraticRankSecond
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      have hFx : (f x)^2≤t^2 :=
        pow_le_pow_left₀ (quadraticRankTrunc_bounds r hr0 t ht x).1
          (quadraticRankTrunc_bounds r hr0 t ht x).2 _
      have he : r x*d x=c*(f x)^2 := by
        by_cases h : r x≤t
        · have h' : f x=r x := by simp [f,quadraticRankTrunc,h]
          simp only [d,h']
          ring
        · have h' : f x=0 := by simp [f,quadraticRankTrunc,h]
          simp [d,h']
      change min 1 (r x*d x)=c*(f x)^2
      rw [he,min_eq_right ((mul_le_mul_of_nonneg_left hFx hc).trans hct2)]
  apply le_csSup (quadraticAllocationSet_upper ν r hr hr0 _)
  exact ⟨d,hd,hD,hB.le,hV⟩

theorem quadraticRank_small_test_scale {t b δ : ℝ} (ht : 0≤t) (hb : 0<b) (hδ : 0<δ) :
    ∃ c : ℝ,0<c ∧ c*t≤1 ∧ c*t^2≤1 ∧ c^2*b∈Ioo (0:ℝ) δ := by
  let c := min (min (1/(t+1)) (1/(t^2+1))) (Real.sqrt (δ/(2*b)))
  have hc : 0<c := by dsimp [c]; positivity
  have hc₁ : c≤1/(t+1) := (min_le_left _ _).trans (min_le_left _ _)
  have hc₂ : c≤1/(t^2+1) := (min_le_left _ _).trans (min_le_right _ _)
  have hc₃ : c≤Real.sqrt (δ/(2*b)) := min_le_right _ _
  have hcb : c^2*b≤δ/2 := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hc₃ 2) hb.le
    rw [Real.sq_sqrt (by positivity : 0≤δ/(2*b))] at h
    convert h using 1
    field_simp
  refine ⟨c,hc,?_,?_,⟨by positivity,hcb.trans_lt (by linarith)⟩⟩
  · have h := (le_div_iff₀ (by positivity : 0<t+1)).mp hc₁
    nlinarith
  · have h := (le_div_iff₀ (by positivity : 0<t^2+1)).mp hc₂
    nlinarith

include hr hr0 in
theorem quadraticRank_rate_controls_trunc (C δ : ℝ) (hC : 0≤C) (hδ : 0<δ)
    (hRate : ∀ ε∈Ioo (0:ℝ) δ,quadraticRankAllocation ν r ε≤C*Real.sqrt ε)
    (t : ℝ) (ht : 0≤t) : Real.sqrt (quadraticRankSecond ν r t)≤C := by
  let b := quadraticRankSecond ν r t
  have hb : 0≤b := quadraticRankSecond_nonneg ν r t
  change Real.sqrt b≤C
  rcases hb.eq_or_lt with hb0|hb'
  · simpa only [←hb0,Real.sqrt_zero] using hC
  · obtain ⟨c,hc,h1,h2,hcb⟩ := quadraticRank_small_test_scale ht hb' hδ
    have h := (quadraticRank_trunc_second_lower ν r hr hr0 t c ht hc.le h1 h2).trans
      (hRate _ hcb)
    change c*b≤C*Real.sqrt (c^2*b) at h
    rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le,←mul_left_comm] at h
    have h' := le_of_mul_le_mul_left h hc
    have hS := Real.sq_sqrt hb
    by_contra! hn
    have hh : 0 < Real.sqrt b*(Real.sqrt b-C) :=
      mul_pos (Real.sqrt_pos.2 hb') (sub_pos.mpr hn)
    nlinarith

include hr hr0 in
theorem quadraticRank_integrable_of_trunc_bound (K : ℝ)
    (hK : ∀ n : ℕ,quadraticRankSecond ν r n≤K) :
    Integrable (fun x=>(r x)^2) ν := by
  let f (n : ℕ) (x : X) := ENNReal.ofReal ((quadraticRankTrunc r n x)^2)
  have hf (n : ℕ) : Measurable (f n) :=
    (((quadraticRankTrunc_measurable r hr n).pow_const 2).ennreal_ofReal)
  have hm : Monotone f := by
    intro n m hnm x
    by_cases hn : r x≤n
    · have hh : r x≤m := hn.trans (by exact_mod_cast hnm)
      simp [f,quadraticRankTrunc,hn,hh]
    · simp [f,quadraticRankTrunc,hn]
  have hsup (x : X) : (⨆ n,f n x)=ENNReal.ofReal ((r x)^2) := by
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases hn : r x≤n <;> simp [f,quadraticRankTrunc,hn]
    · obtain ⟨n,hn⟩ := exists_nat_gt (r x)
      exact (by simp [f,quadraticRankTrunc,hn.le] :
        ENNReal.ofReal ((r x)^2)=f n x).le.trans (le_iSup (fun n=>f n x) n)
  refine ⟨(hr.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x=>sq_nonneg (r x))]
  simp_rw [←hsup]
  rw [lintegral_iSup hf hm]
  refine lt_of_le_of_lt (iSup_le fun n=>?_) (show ENNReal.ofReal K<⊤ from ENNReal.ofReal_lt_top)
  change (∫⁻ x,ENNReal.ofReal ((quadraticRankTrunc r n x)^2) ∂ν)≤ENNReal.ofReal K
  rw [←ofReal_integral_eq_lintegral_ofReal (quadraticRankTrunc_sq_integrable ν r hr hr0 n (Nat.cast_nonneg _))
    (ae_of_all _ fun x=>sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hK n)

include hr hr0 in
theorem quadraticRank_second_moment_iff :
    RateAtZero (quadraticRankAllocation ν r) Real.sqrt ↔ Integrable (fun x=>(r x)^2) ν := by
  constructor
  · rintro ⟨C,hC,δ,hδ,hRate⟩
    apply quadraticRank_integrable_of_trunc_bound ν r hr hr0 (C^2)
    intro n
    have h := quadraticRank_rate_controls_trunc ν r hr hr0 C δ hC.le hδ hRate n (Nat.cast_nonneg _)
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt (quadraticRankSecond_nonneg ν r _)] at hh
  · intro h
    refine ⟨1+Real.sqrt (∫ x,(r x)^2 ∂ν),by positivity,1,zero_lt_one,?_⟩
    intro ε hε
    exact (quadraticRank_global_second_upper ν r hr hr0 ε hε.1.le h).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

include hr hr0 in
theorem quadraticRank_not_little_of_positive_trunc {t : ℝ} (ht : 0≤t)
    (hb : 0<quadraticRankSecond ν r t) :
    ¬LittleRateAtZero (quadraticRankAllocation ν r) Real.sqrt := by
  intro h
  let C := Real.sqrt (quadraticRankSecond ν r t)/2
  have hc : 0<C := by dsimp [C]; positivity
  obtain ⟨δ,hδ,hB⟩ := h C hc
  have hh := quadraticRank_rate_controls_trunc ν r hr hr0 C δ hc.le hδ hB t ht
  change Real.sqrt (quadraticRankSecond ν r t)≤Real.sqrt (quadraticRankSecond ν r t)/2 at hh
  linarith [Real.sqrt_pos.2 hb]

#print axioms quadraticRank_second_moment_iff
#print axioms quadraticRank_not_little_of_positive_trunc

def WeakRankMoment (ν : Measure X) (r : X→ℝ) (p : ℝ) : Prop :=
  ∃ C : ℝ,0≤C ∧ ∀ t≥1,t^p*quadraticRankTail ν r t≤C

theorem weakRankMoment_iff_bddAbove (p : ℝ) :
    WeakRankMoment ν r p ↔
      BddAbove {z : ℝ | ∃ t≥1,z=t^p*quadraticRankTail ν r t} := by
  constructor
  · rintro ⟨C,_,hC⟩
    refine ⟨C,?_⟩
    intro x hx
    obtain ⟨t,ht,he⟩ := hx
    exact he.trans_le (hC t ht)
  · rintro ⟨C,hC⟩
    exact ⟨max 0 C,le_max_left _ _,fun t ht=>(hC ⟨t,ht,rfl⟩).trans (le_max_right _ _)⟩

include hr hr0 in
theorem quadraticRank_tail_lower {t : ℝ} (ht : 1≤t) :
    quadraticRankTail ν r t≤quadraticRankAllocation ν r (quadraticRankTail ν r t/t^2) := by
  let A := {x : X | t≤r x}
  let d := A.indicator (fun _=>(1/t : ℝ))
  have hA : MeasurableSet A := measurableSet_le measurable_const hr
  have hT : 0<t := zero_lt_one.trans_le ht
  have hd : Measurable d := measurable_const.indicator hA
  have hD (x : X) : d x∈Icc (0:ℝ) 1 := by
    by_cases hx : x∈A
    · have he : (1:ℝ)/t∈Icc 0 1 := ⟨by positivity,(div_le_iff₀ hT).2 (by simpa using ht)⟩
      simpa [d,hx] using he
    · simp [d,hx]
  apply le_csSup (quadraticAllocationSet_upper ν r hr hr0 _)
  refine ⟨d,hd,hD,?_,?_⟩
  · have he : (fun x=>d x^2)=A.indicator (fun _=> (1/t : ℝ)^2) := by
      funext x
      by_cases hx : x∈A <;> simp [d,hx]
    rw [he,integral_indicator hA,integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul]
    unfold quadraticRankTail
    simp [A,measureReal_def,div_eq_mul_inv]
  · have he : (fun x=>min 1 (r x*d x))=A.indicator (fun _=> (1:ℝ)) := by
      funext x
      by_cases hx : x∈A
      · simp only [d,Set.indicator_of_mem hx]
        exact min_eq_left (by
          change t≤r x at hx
          rw [mul_one_div]
          exact (le_div_iff₀ hT).2 (by simpa using hx))
      · simp [d,hx]
    rw [he,integral_indicator hA,integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
    rfl

theorem quadraticRank_power_cancel {u t a C : ℝ} (hu : 0<u) (ht : 0<t) (ha : a<1)
    (h : u≤C*(u/t^2)^a) :
    t^(2*a/(1-a))*u≤C^(1/(1-a)) := by
  have h1 : 0<1-a := sub_pos.mpr ha
  have hp : 0<(1-a)⁻¹ := inv_pos.mpr h1
  rw [Real.div_rpow hu.le (sq_nonneg t),←Real.rpow_natCast t 2,←Real.rpow_mul ht.le] at h
  have hT : 0<t^(2*a) := Real.rpow_pos_of_pos ht _
  have hU : 0<u^a := Real.rpow_pos_of_pos hu _
  have hmul : u*t^(2*a)≤C*u^a := by
    rw [←mul_div_assoc] at h
    exact (le_div_iff₀ hT).mp h
  let v := t^(2*a/(1-a))*u
  have hv : 0<v := mul_pos (Real.rpow_pos_of_pos ht _) hu
  have he : v^(1-a)*u^a=u*t^(2*a) := by
    dsimp [v]
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) hu.le,←Real.rpow_mul ht.le,
      mul_assoc,←Real.rpow_add hu,show 1-a+a=1 by ring,Real.rpow_one,
      div_mul_cancel₀ _ h1.ne',mul_comm]
  have h' : v^(1-a)≤C := le_of_mul_le_mul_right (he.trans_le hmul) hU
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hv.le _) h' hp.le
  rw [←Real.rpow_mul hv.le, mul_inv_cancel₀ h1.ne',Real.rpow_one] at hh
  simpa only [one_div] using hh

include hr hr0 in
theorem quadraticRank_power_necessity {a : ℝ} (ha : 0<a) (ha1 : a<1)
    (hRate : RateAtZero (quadraticRankAllocation ν r) (fun ε=>ε^a)) :
    WeakRankMoment ν r (2*a/(1-a)) := by
  obtain ⟨C,hC,δ,hδ,hb⟩ := hRate
  let p := 2*a/(1-a)
  let M := ν.real univ
  let s := 1+Real.sqrt (M/δ)
  have hp : 0≤p := by dsimp [p]; positivity
  have hM : 0≤M := ENNReal.toReal_nonneg
  have hs : 1≤s := by dsimp [s]; linarith [Real.sqrt_nonneg (M/δ)]
  have hs' : M/δ<s^2 := by
    dsimp [s]
    nlinarith [Real.sq_sqrt (div_nonneg hM hδ.le),Real.sqrt_nonneg (M/δ)]
  refine ⟨max (s^p*M) (C^(1/(1-a))),le_max_of_le_left
    (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hs) _) hM),?_⟩
  intro t ht
  have hT : 0<t := zero_lt_one.trans_le ht
  let u := quadraticRankTail ν r t
  have hu : 0≤u := quadraticRankTail_nonneg ν r _
  by_cases hts : t≤s
  · exact (mul_le_mul (Real.rpow_le_rpow hT.le hts hp) (quadraticRankTail_le_mass ν r t)
      hu (Real.rpow_nonneg (zero_le_one.trans hs) _)).trans (le_max_left _ _)
  · by_cases h0 : u=0
    · change t^p*u≤_
      rw [h0,mul_zero]
      exact le_max_of_le_left (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hs) _) hM)
    · have hu' : 0<u := lt_of_le_of_ne hu (Ne.symm h0)
      have hTs : M/δ<t^2 := hs'.trans_le
        (pow_le_pow_left₀ (zero_le_one.trans hs) (le_of_not_ge hts) 2)
      have hd : u/t^2<δ := by
        apply (div_lt_iff₀ (sq_pos_of_pos hT)).2
        have h := (div_lt_iff₀ hδ).mp hTs
        linarith [quadraticRankTail_le_mass ν r t]
      have hh := (quadraticRank_tail_lower ν r hr hr0 ht).trans (hb _ ⟨by positivity,hd⟩)
      exact (quadraticRank_power_cancel hu' hT ha1 hh).trans (le_max_right _ _)

#print axioms quadraticRank_power_necessity

def quadraticRankDyadTerm (k : ℕ) : X→ℝ :=
  ({x : X|(2:ℝ)^k≤r x}).indicator (fun _=>((2:ℝ)^(k+1))^2)

theorem quadraticRankDyadTerm_nonneg (k : ℕ) (x : X) :
    0≤quadraticRankDyadTerm r k x := by
  by_cases hx : (2:ℝ)^k≤r x <;> simp [quadraticRankDyadTerm,hx]

include hr in
theorem quadraticRankDyadTerm_integrable (k : ℕ) :
    Integrable (quadraticRankDyadTerm r k) ν :=
  (integrable_const _).indicator (measurableSet_le measurable_const hr)

include hr0 in
theorem quadraticRankDyad_point (n : ℕ) (x : X) :
    (quadraticRankTrunc r ((2:ℝ)^n) x)^2 ≤ 1+∑ k ∈ Finset.range n,quadraticRankDyadTerm r k x := by
  induction n with
  | zero =>
    simp only [pow_zero,Finset.range_zero,Finset.sum_empty,add_zero]
    exact pow_le_one₀ (quadraticRankTrunc_bounds r hr0 1 zero_le_one x).1
      (quadraticRankTrunc_bounds r hr0 1 zero_le_one x).2
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : r x≤(2:ℝ)^n
    · have hn : (2:ℝ)^n≤2^(n+1) := by
        rw [pow_succ]
        nlinarith [pow_nonneg (show (0:ℝ)≤2 by norm_num) n]
      have h' := h.trans hn
      have hE : quadraticRankTrunc r ((2:ℝ)^n) x=r x := by simp [quadraticRankTrunc,h]
      have hE' : quadraticRankTrunc r ((2:ℝ)^(n+1)) x=r x := by simp [quadraticRankTrunc,h']
      rw [hE'] 
      rw [hE] at ih
      linarith [quadraticRankDyadTerm_nonneg r n x]
    · have hT : quadraticRankDyadTerm r n x=((2:ℝ)^(n+1))^2 := by
        exact Set.indicator_of_mem (show x∈{z : X | (2:ℝ)^n≤r z} from (lt_of_not_ge h).le) _
      have hBound := quadraticRankTrunc_bounds r hr0 ((2:ℝ)^(n+1)) (by positivity) x
      have hh := pow_le_pow_left₀ hBound.1 hBound.2 2
      have hSum : 0≤∑ k ∈ Finset.range n,quadraticRankDyadTerm r k x :=
        Finset.sum_nonneg (fun k _=>quadraticRankDyadTerm_nonneg r k x)
      rw [hT]
      linarith

include hr in
theorem quadraticRankDyadTerm_integral (k : ℕ) :
    (∫ x,quadraticRankDyadTerm r k x ∂ν)=((2:ℝ)^(k+1))^2*quadraticRankTail ν r ((2:ℝ)^k) := by
  rw [quadraticRankDyadTerm,integral_indicator (measurableSet_le measurable_const hr),integral_const,
    measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_comm]
  rfl

include hr hr0 in
theorem quadraticRankSecond_dyadic_moment {p : ℝ} (hp : p<2) {K : ℝ} (hK0 : 0≤K)
    (hK : ∀ t≥1,t^p*quadraticRankTail ν r t≤K) (n : ℕ) :
    quadraticRankSecond ν r ((2:ℝ)^n) ≤
      (ν.real univ+4*K/((2:ℝ)^(2-p)-1))*((2:ℝ)^n)^(2-p) := by
  let q : ℝ := (2:ℝ)^(2-p)
  have hq : 1<q := by
    dsimp [q]
    exact Real.one_lt_rpow (by norm_num) (sub_pos.mpr hp)
  have hqN : 1≤q^n := one_le_pow₀ hq.le
  have hI : Integrable (fun x=>∑ k∈Finset.range n,quadraticRankDyadTerm r k x) ν :=
    integrable_finsetSum _ (fun k _=>quadraticRankDyadTerm_integrable ν r hr k)
  have h := integral_mono (quadraticRankTrunc_sq_integrable ν r hr hr0 ((2:ℝ)^n) (by positivity))
    ((integrable_const (1:ℝ)).add hI) (quadraticRankDyad_point r hr0 n)
  change quadraticRankSecond ν r ((2:ℝ)^n)≤∫ x,1+(∑ k ∈ Finset.range n,quadraticRankDyadTerm r k x) ∂ν at h
  rw [integral_add (integrable_const _) hI,integral_const,smul_eq_mul,mul_one,integral_finsetSum _ (fun k _=>
    quadraticRankDyadTerm_integrable ν r hr k)] at h
  have hS : (∑ k∈Finset.range n,∫ x,quadraticRankDyadTerm r k x ∂ν)≤∑ k∈Finset.range n,4*K*q^k := by
    apply Finset.sum_le_sum
    intro k _
    have h1 : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
    have hP : 0<(2:ℝ)^k := zero_lt_one.trans_le h1
    have h2 := hK ((2:ℝ)^k) h1
    have he : ((2:ℝ)^(k+1))^2=4*((2:ℝ)^k)^p*q^k := by
      rw [show q^k=((2:ℝ)^k)^(2-p) from Real.rpow_pow_comm (by norm_num) _ _,
        mul_assoc,←Real.rpow_add hP,
        show p+(2-p)=2 by ring,Real.rpow_two,pow_succ]
      ring
    rw [quadraticRankDyadTerm_integral ν r hr,he]
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤4))
      (pow_nonneg (zero_le_one.trans hq.le) k) using 1; ring
  have hGeom : (∑ k∈Finset.range n,q^k)≤q^n/(q-1) := by
    apply (le_div_iff₀ (sub_pos.mpr hq)).2
    rw [geom_sum_mul]
    linarith
  rw [←Finset.mul_sum] at hS
  have hh := h.trans (add_le_add le_rfl (hS.trans (mul_le_mul_of_nonneg_left hGeom (by positivity))))
  change quadraticRankSecond ν r ((2:ℝ)^n)≤ν.real univ+4*K*(q^n/(q-1)) at hh
  rw [←Real.rpow_pow_comm (by norm_num : (0:ℝ)≤2)]
  exact hh.trans (by
    change ν.real univ+4*K*(q^n/(q-1))≤(ν.real univ+4*K/(q-1))*q^n
    have hM : ν.real univ≤ν.real univ*q^n := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hqN (show 0≤ν.real univ from ENNReal.toReal_nonneg)
    calc
      _ ≤ ν.real univ*q^n+4*K*(q^n/(q-1)) := add_le_add hM le_rfl
      _ = _ := by ring)

theorem quadraticRank_dyadic_bracket (t : ℝ) (ht : 1≤t) :
    ∃ n : ℕ, t≤(2:ℝ)^n ∧ (2:ℝ)^n≤2*t := by
  have hEx : ∃ n : ℕ,t≤(2:ℝ)^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ)<2)
    exact ⟨n,hn.le⟩
  refine ⟨Nat.find hEx,Nat.find_spec hEx,?_⟩
  generalize hg : Nat.find hEx=n
  cases n with
  | zero => simp only [pow_zero]; linarith
  | succ n =>
    have h := Nat.find_min hEx (show n<Nat.find hEx by rw [hg]; omega)
    have hn : (2:ℝ)^n<t := lt_of_not_ge h
    rw [pow_succ]
    linarith

#print axioms quadraticRankSecond_dyadic_moment

include hr hr0 in
theorem quadraticRank_power_sufficiency {a : ℝ} (ha : 0<a) (ha2 : a<1/2)
    (hM : WeakRankMoment ν r (2*a/(1-a))) :
    RateAtZero (quadraticRankAllocation ν r) (fun ε=>ε^a) := by
  let p := 2*a/(1-a)
  have h1 : 0<1-a := by linarith
  have hp : 0<p := by dsimp [p]; positivity
  have hp' : p<2 := by
    dsimp [p]
    apply (div_lt_iff₀ h1).2
    linarith
  obtain ⟨K,hK0,hK⟩ := hM
  let A := ν.real univ+4*K/((2:ℝ)^(2-p)-1)
  have hq : 1<(2:ℝ)^(2-p) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hp')
  have hA : 0≤A := add_nonneg ENNReal.toReal_nonneg
    (div_nonneg (mul_nonneg (by norm_num) hK0) (sub_nonneg.mpr hq.le))
  let C := Real.sqrt A*(2:ℝ)^((2-p)/2)+K
  have hC : 0≤C := add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by norm_num) _)) hK0
  refine ⟨C+1,by linarith,1,zero_lt_one,?_⟩
  intro ε hε
  have he0 : 0<ε := hε.1
  have he1 : ε<1 := hε.2
  let t := ε^(-(1-a)/2)
  have ht : 1≤t := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he0 he1.le (by linarith)
  have htp : 0<t := zero_lt_one.trans_le ht
  obtain ⟨n,htn,hn⟩ := quadraticRank_dyadic_bracket t ht
  let u : ℝ := (2:ℝ)^n
  have hu : 1≤u := ht.trans htn
  have hu0 : 0≤u := zero_le_one.trans hu
  have hP : t^p*quadraticRankTail ν r u≤K :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow htp.le htn hp.le)
      (quadraticRankTail_nonneg ν r u)).trans (hK u hu)
  have hTail : quadraticRankTail ν r u≤K*ε^a := by
    have hh : quadraticRankTail ν r u≤K/(t^p) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos htp p)).2
        ((mul_comm (quadraticRankTail ν r u) (t^p)).trans_le hP)
    have hExp : (-(1-a)/2)*p=-a := by
      dsimp [p]
      field_simp
    have he : t^p=(ε^a)⁻¹ := by
      dsimp [t]
      rw [←Real.rpow_mul he0.le,hExp,Real.rpow_neg he0.le]
    rw [he,div_inv_eq_mul] at hh
    exact hh
  have hMom : quadraticRankSecond ν r u≤A*(2*t)^(2-p) :=
    (quadraticRankSecond_dyadic_moment ν r hr hr0 hp' hK0 hK n).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0 hn (sub_nonneg.mpr hp'.le)) hA)
  have hD := (quadraticRank_truncated_second_upper ν r hr hr0 ε he0.le u hu0).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMom) (Real.sqrt_nonneg ε)) hTail)
  have he : Real.sqrt (A*(2*t)^(2-p))*Real.sqrt ε =
      Real.sqrt A*(2:ℝ)^((2-p)/2)*ε^a := by
    rw [Real.sqrt_mul hA,Real.sqrt_eq_rpow ((2*t)^(2-p)),←Real.rpow_mul (by positivity : 0≤2*t),
      show (2-p)*(1/2)=(2-p)/2 by ring,Real.mul_rpow (by norm_num : (0:ℝ)≤2) htp.le]
    have hh : (-(1-a)/2)*((2-p)/2)+1/2=a := by
      dsimp [p]
      field_simp
      ring
    have hPow : t^((2-p)/2)*Real.sqrt ε=ε^a := by
      rw [Real.sqrt_eq_rpow,show t=ε^(-(1-a)/2) from rfl,←Real.rpow_mul he0.le,←Real.rpow_add he0,hh]
    rw [←mul_assoc,mul_assoc (Real.sqrt A*2^((2-p)/2)),hPow]
  rw [he,←add_mul] at hD
  exact hD.trans (mul_le_mul_of_nonneg_right (by change C≤C+1; linarith) (Real.rpow_nonneg he0.le _))

include hr hr0 in
theorem quadraticRank_weak_power_iff {a : ℝ} (ha : 0<a) (ha2 : a<1/2) :
    RateAtZero (quadraticRankAllocation ν r) (fun ε=>ε^a) ↔
      WeakRankMoment ν r (2*a/(1-a)) :=
  ⟨quadraticRank_power_necessity ν r hr hr0 ha (by linarith),
    quadraticRank_power_sufficiency ν r hr hr0 ha ha2⟩

#print axioms quadraticRank_weak_power_iff

include hr hr0 in
theorem quadraticRank_positive_mass_not_little (hOne : ∀ᵐ x ∂ν,1≤r x)
    (hM : 0<ν univ) : ¬LittleRateAtZero (quadraticRankAllocation ν r) Real.sqrt := by
  let b := ν.real univ
  have hb : 0<b := ENNReal.toReal_pos (ne_of_gt hM) (measure_ne_top _ _)
  let C := Real.sqrt b/2
  have hC : 0<C := by dsimp [C]; positivity
  intro h
  obtain ⟨δ,hδ,hU⟩ := h C hC
  obtain ⟨c,hc,h1,_,hcδ⟩ := quadraticRank_small_test_scale (t:=1) zero_le_one hb hδ
  have hc1 : c≤1 := by simpa only [mul_one] using h1
  let d : X→ℝ := fun _=>c
  have hbD : (∫ x,(d x)^2 ∂ν)=c^2*b := by
    change (∫ _ : X,c^2 ∂ν)=_
    rw [integral_const,smul_eq_mul,mul_comm]
  have hi : Integrable (fun x=>min 1 (r x*d x)) ν :=
    threshold_real_bounded_integrable _ (measurable_const.min (hr.mul measurable_const))
      (fun x=>⟨le_min zero_le_one (mul_nonneg (hr0 x) hc.le),min_le_left _ _⟩)
  have hlow : c*b ≤ ∫ x,min 1 (r x*d x) ∂ν := by
    have hL := integral_mono_ae (integrable_const c) hi (by
      filter_upwards [hOne] with x hx
      change c≤min 1 (r x*c)
      exact le_min hc1 (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hx hc.le))
    change c*ν.real univ≤_
    simpa only [integral_const,smul_eq_mul,mul_comm (ν.real univ) c] using hL
  have hLow := hlow.trans (le_csSup (quadraticAllocationSet_upper ν r hr hr0 (c^2*b))
    ⟨d,measurable_const,fun _=>⟨hc.le,hc1⟩,hbD.le,rfl⟩)
  have hh := hLow.trans (hU _ hcδ)
  rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le,←mul_left_comm] at hh
  have he := le_of_mul_le_mul_left hh hc
  have hs := Real.sq_sqrt hb.le
  dsimp [C] at he
  nlinarith

theorem quadraticRate_sandwich {A D g : ℝ→ℝ} {h c K : ℝ}
    (hh : 0≤h) (hc : 0<c) (hK : 0<K) (_hG : ∀ x>0,0≤g x)
    (hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0))
    (hB : ∀ x>0,max h (c*D x)≤A x ∧ A x≤h+K*D x) :
    RateAtZero A g ↔ h=0 ∧ RateAtZero D g := by
  constructor
  · rintro ⟨C,hC,δ,hδ,hU⟩
    have he : ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioo 0 δ :=
      mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ,hδ,Subset.rfl⟩
    have hG' : Tendsto (fun x=>C*g x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hg (f:=fun _=>C)
    have h0 : h=0 := le_antisymm (ge_of_tendsto hG' (by
      filter_upwards [he] with x hx
      exact ((le_max_left _ _).trans (hB x hx.1).1).trans (hU x hx))) hh
    refine ⟨h0,C/c,by positivity,δ,hδ,?_⟩
    intro ε hε
    have hUC := ((le_max_right _ _).trans (hB ε hε.1).1).trans (hU ε hε)
    have hD : D ε≤C*g ε/c :=
      (le_div_iff₀ hc).mpr ((mul_comm (D ε) c).trans_le hUC)
    exact hD.trans_eq (by ring)
  · rintro ⟨rfl,C,hC,δ,hδ,hD⟩
    refine ⟨K*C,by positivity,δ,hδ,?_⟩
    intro ε hε
    have h := (hB ε hε.1).2
    exact (by simpa only [zero_add] using h : A ε≤K*D ε).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hD ε hε) hK.le)

theorem quadraticRate_little_sandwich {A D g : ℝ→ℝ} {h c : ℝ}
    (hc : 0<c) (hB : ∀ x>0,max h (c*D x)≤A x) :
    LittleRateAtZero A g→LittleRateAtZero D g := by
  intro hA C hC
  obtain ⟨δ,hδ,h⟩ := hA (c*C) (mul_pos hc hC)
  refine ⟨δ,hδ,fun ε hε=>?_⟩
  have hh := ((le_max_right _ _).trans (hB ε hε.1)).trans (h ε hε)
  rw [mul_assoc] at hh
  exact le_of_mul_le_mul_left hh hc

#print axioms quadraticRank_positive_mass_not_little
#print axioms quadraticRate_sandwich

end QuadraticMomentRates

section PrintedSecondMomentCorollary
universe us ub uy
variable {S : Type us} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B] [Nonempty Y]
variable {P : Y→Measure S} [∀ i,IsFiniteMeasure (P i)]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1750000

def fairRankSecondMomentFinite (μ : Measure B) (R : ℕ→Set B) : Prop :=
  (∫⁻ x in fairFiniteRankPart R,ENNReal.ofReal ((fairFiniteRankLogTwo R x)^2) ∂μ)<⊤

def fairRankWeakMomentFinite (μ : Measure B) (R : ℕ→Set B) (s : ℝ) : Prop :=
  BddAbove {z : ℝ | ∃ t≥1,z=t^s*(μ (fairFiniteRankPart R∩{x | t≤fairFiniteRankLogTwo R x})).toReal}

theorem fairRankWeakMoment_iff_allocation (μ : Measure B) [IsFiniteMeasure μ] (R : ℕ→Set B)
    (hR : ∀ n,MeasurableSet (R n)) (s : ℝ) :
    fairRankWeakMomentFinite μ R s↔
      WeakRankMoment (μ.restrict (fairFiniteRankPart R)) (fairFiniteRankLogTwo R) s := by
  rw [weakRankMoment_iff_bddAbove,fairRankWeakMomentFinite]
  simp only [quadraticRankTail,measureReal_def,
    Measure.restrict_apply (measurableSet_le measurable_const (fairFiniteRankLogTwo_measurable hR)),
    inter_comm]

theorem fairRankSecondMoment_iff_allocation (μ : Measure B) (R : ℕ→Set B)
    (hR : ∀ n,MeasurableSet (R n)) :
    fairRankSecondMomentFinite μ R↔
      Integrable (fun x=>(fairFiniteRankLogTwo R x)^2) (μ.restrict (fairFiniteRankPart R)) := by
  unfold fairRankSecondMomentFinite
  rw [Integrable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x=>sq_nonneg (fairFiniteRankLogTwo R x)))]
  exact ⟨fun h=>⟨((fairFiniteRankLogTwo_measurable hR).pow_const 2).aestronglyMeasurable,h⟩,And.right⟩

theorem fairRankLogTwo_one_on_finite_rank {R : ℕ→Set B} (hR : Antitone R)
    {x : B} (hx : x∈fairFiniteRankPart R) : 1≤fairFiniteRankLogTwo R x := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  rw [fairFiniteRankLogTwo_spec hR hn]
  have h₂ : (2:ℝ)≤((n+2:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 2 n
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).2
    (by simpa only [one_mul] using Real.log_le_log (by norm_num : (0:ℝ)<2) h₂)

theorem printed_brier_second_moment_endpoint (hp : Measurable p)
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ) :
    ∃ R : ℕ→Set B,Antitone R ∧
      (∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ∀ strict : Bool,
      (Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (fairCoinSquareModulus.{us,ub,uy} hp P μ R strict) Real.sqrt ↔
        μ (⋂ n,R n)=0 ∧ fairRankSecondMomentFinite μ R) ∧
      (∀ a : ℝ,0<a→a<1/2→
        (Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (fairCoinSquareModulus.{us,ub,uy} hp P μ R strict) (fun ε=>ε^a) ↔
          μ (⋂ n,R n)=0 ∧ fairRankWeakMomentFinite μ R (2*a/(1-a)))) ∧
      (0<μ (fairFiniteRankPart R)→
        ¬Asymptotics.IsLittleO (𝓝[>] (0:ℝ)) (fairCoinSquareModulus.{us,ub,uy} hp P μ R strict) Real.sqrt) := by
  obtain ⟨R,hR,hLevel,hRates⟩ := printed_one_fair_coin.{us,ub,uy} hp hP hFull
  have hRm : ∀ n,MeasurableSet (R n) := fun n=>(hLevel n).1
  let ν := μ.restrict (fairFiniteRankPart R)
  let r := fairFiniteRankLogTwo R
  have hr : Measurable r := fairFiniteRankLogTwo_measurable hRm
  have hr0 : ∀ x,0≤r x := fairFiniteRankLogTwo_nonneg
  have hRankZero : (μ (⋂ n,R n)).toReal=0 ↔ μ (⋂ n,R n)=0 := by
    rw [←ENNReal.toReal_zero]
    exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top
  refine ⟨R,hR,hLevel,fun strict=>?_⟩
  have hG := (hRates strict).1
  let c := Real.log 2/16
  have hc : 0<c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let A := fairCoinSquareModulus.{us,ub,uy} hp P μ R strict
  have hA : ∀ ε>0,0≤A ε := fun ε _=>fairCoinSquareModulus_nonneg hp P μ R strict ε
  have hS : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [ContinuousWithinAt,Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.continuousWithinAt : ContinuousWithinAt Real.sqrt (Ioi 0) 0)
  refine ⟨?_,?_,?_⟩
  · rw [←nonnegative_rate_iff_bigO A Real.sqrt hA (fun x _=>Real.sqrt_nonneg x),
      quadraticRate_sandwich ENNReal.toReal_nonneg hc (by norm_num : (0:ℝ)<8)
        (fun x _=>Real.sqrt_nonneg x) hS hG]
    change ((μ (⋂ n,R n)).toReal=0 ∧ RateAtZero (quadraticRankAllocation ν r) Real.sqrt) ↔ _
    rw [quadraticRank_second_moment_iff ν r hr hr0,hRankZero,
      fairRankSecondMoment_iff_allocation μ R hRm]
  · intro a ha ha2
    have hPow : Tendsto (fun x : ℝ=>x^a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [ContinuousWithinAt,Real.zero_rpow ha.ne'] using
        ((Real.continuous_rpow_const ha.le).continuousAt.continuousWithinAt :
          ContinuousWithinAt (fun x : ℝ=>x^a) (Ioi 0) 0)
    rw [←nonnegative_rate_iff_bigO A (fun x=>x^a) hA (fun x hx=>Real.rpow_nonneg hx.le a),
      quadraticRate_sandwich ENNReal.toReal_nonneg hc (by norm_num : (0:ℝ)<8)
        (fun x hx=>Real.rpow_nonneg hx.le a) hPow hG]
    change ((μ (⋂ n,R n)).toReal=0 ∧ RateAtZero (quadraticRankAllocation ν r) (fun ε=>ε^a)) ↔ _
    rw [quadraticRank_weak_power_iff ν r hr hr0 ha ha2,hRankZero,
      fairRankWeakMoment_iff_allocation μ R hRm]
  · intro hV hRate
    have hVmeas : MeasurableSet (fairFiniteRankPart R) :=
      MeasurableSet.iUnion (fun m=>(hRm _).diff (hRm _))
    have hOne : ∀ᵐ x ∂ν,1≤r x :=
      (ae_restrict_mem hVmeas).mono (fun _=>fairRankLogTwo_one_on_finite_rank hR)
    have hν : 0<ν univ := by
      change 0<(μ.restrict (fairFiniteRankPart R)) univ
      rw [Measure.restrict_apply_univ]
      exact hV
    apply quadraticRank_positive_mass_not_little ν r hr hr0 hOne hν
    exact quadraticRate_little_sandwich hc (fun x hx=>(hG x hx).1)
      ((nonnegative_littleRate_iff_littleO A Real.sqrt hA (fun x _=>Real.sqrt_nonneg x)).mpr hRate)

#print axioms printed_brier_second_moment_endpoint
end PrintedSecondMomentCorollary
end
end InvariantsAndUniversality.MeasureGeometry
