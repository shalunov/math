module
public import SKNativeThresholdDilationSaturation
public import SKNativeThresholdPhase

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Topology Classical
namespace SKCold

def inverseSquare (a : ℝ) : ℝ := a⁻¹*a⁻¹

theorem inverseSquare_cap {a : ℝ} (ha : 1≤a) : inverseSquare a∈Icc (0:ℝ) 1 := by
  unfold inverseSquare
  have h := zero_le_one.trans ha
  exact ⟨mul_nonneg (inv_nonneg.mpr h) (inv_nonneg.mpr h),
    mul_le_one₀ (inv_le_one_of_one_le₀ ha) (inv_nonneg.mpr h) (inv_le_one_of_one_le₀ ha)⟩

def scaledPicard (μ : Measure PathP) [IsProbabilityMeasure μ]
    {b : ℝ} (hb : b∈Icc (0:ℝ) 1) : ℕ→ColdIterBath
  | 0 => iterZeroBath
  | n+1 => physicalFreeLineUpdate μ (colderScale b hb (scaledPicard μ hb n))

theorem scaledPicard_nonneg {μ : Measure PathP} [IsProbabilityMeasure μ] {r b : ℝ}
    (prior : RateP r μ) (hr : 0<r) (hb : b∈Icc (0:ℝ) 1) (n : ℕ) :
    ∀ t,0≤(scaledPicard μ hb n).val t := by
  induction n with
  | zero => intro t; exact le_rfl
  | succ n ih =>
    intro t
    exact (physicalFreeLineUpdate_pos prior hr (fun u=>mul_nonneg hb.1 (ih u)) t).le

theorem scaledPicard_mono_loading {μ : Measure PathP} [IsProbabilityMeasure μ] {r b c : ℝ}
    (prior : RateP r μ) (hr : 0<r) (hb : b∈Icc (0:ℝ) 1) (hc : c∈Icc (0:ℝ) 1)
    (hbc : b≤c) (n : ℕ) (t : ℝ) :
    (scaledPicard μ hb n).val t≤(scaledPicard μ hc n).val t := by
  induction n generalizing t with
  | zero => exact le_rfl
  | succ n ih =>
    apply physicalFreeLineUpdate_mono prior hr
    · exact fun u=>mul_nonneg hb.1 (scaledPicard_nonneg prior hr hb n u)
    · intro u
      exact mul_le_mul hbc (ih u) (scaledPicard_nonneg prior hr hb n u) hc.1

theorem scaledPicard_actual_fast_rate
    {μ₁ μ₂ : Measure PathP} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {r a : ℝ} (prior₁ : RateP r μ₁) (prior₂ : RateP (a*r) μ₂)
    (hr : 0<r) (ha : 1≤a) (hSize : ContainingWindowSizeMono μ₁) (n : ℕ) :
    physicalFreeLineIter μ₂ n=coldDilate a (scaledPicard μ₁ (inverseSquare_cap ha) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Subtype.ext
    funext t
    change (physicalFreeLineUpdate μ₂ (physicalFreeLineIter μ₂ n)).val t=
      (physicalFreeLineUpdate μ₁ (colderScale (inverseSquare a) (inverseSquare_cap ha)
        (scaledPicard μ₁ (inverseSquare_cap ha) n))).val (a*t)
    rw [ih]
    exact physicalFreeLineUpdate_dilate_eq prior₁ prior₂ hr ha hSize
      (scaledPicard_nonneg prior₁ hr (inverseSquare_cap ha) n) t

theorem scaledPicard_least_fast_rate
    {μ₁ μ₂ : Measure PathP} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {r a : ℝ} (prior₁ : RateP r μ₁) (prior₂ : RateP (a*r) μ₂)
    (hr : 0<r) (ha : 1≤a) (hSize : ContainingWindowSizeMono μ₁) :
    physicalLineLeast μ₂=coldDilate a (depthSupBath (scaledPicard μ₁ (inverseSquare_cap ha))) := by
  apply Subtype.ext
  funext t
  change (⨆ n : ℕ,(physicalFreeLineIter μ₂ n).val t)=
    (⨆ n : ℕ,(scaledPicard μ₁ (inverseSquare_cap ha) n).val (a*t))
  simp only [scaledPicard_actual_fast_rate prior₁ prior₂ hr ha hSize,coldDilate]

theorem fixedAtSlow_of_fastLeast
    {μ₁ μ₂ : Measure PathP} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {r a : ℝ} (prior₁ : RateP r μ₁) (prior₂ : RateP (a*r) μ₂) (hr : 0<r) (ha : 1≤a) (hSize : ContainingWindowSizeMono μ₁) :
    let J := depthSupBath (scaledPicard μ₁ (inverseSquare_cap ha))
    physicalFreeLineUpdate μ₁ (colderScale (inverseSquare a) (inverseSquare_cap ha) J)=J := by
  intro J
  have ha0 := zero_lt_one.trans_le ha
  have hN := depthSupBath_nonneg _ (scaledPicard_nonneg prior₁ hr (inverseSquare_cap ha))
  have hF := scaledPicard_least_fast_rate prior₁ prior₂ hr ha hSize
  apply Subtype.ext
  funext t
  have ht : a*(t/a)=t := (mul_comm _ _).trans (div_mul_cancel₀ t ha0.ne')
  have h := physicalFreeLineUpdate_dilate_eq prior₁ prior₂ hr ha hSize hN (t/a)
  change (physicalFreeLineUpdate μ₂ (coldDilate a J)).val (t/a)=
    (physicalFreeLineUpdate μ₁ (colderScale (inverseSquare a) (inverseSquare_cap ha) J)).val (a*(t/a)) at h
  rw [←hF,physicalLineLeast_fixed prior₂ (mul_pos ha0 hr),hF,ht] at h
  exact h.symm.trans (congrArg J.val ht)

/-- Exact attainment without a changing-rate continuum limit. Every
candidate is put on the same source telegraph at r before passage. -/
theorem physical_cap_attains_by_exact_dilation (μ : ℝ→Measure PathP)
    [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    (hSize : ∀ r>0,ContainingWindowSizeMono (μ r))
    {r : ℝ} (hr : 0<r) {a : ℕ→ℝ} (ha : Antitone a)
    (ha1 : ∀ n,1≤a n) (ht : Tendsto a atTop (𝓝 1))
    (hC : ∀ n,CappedPhysicalLine (μ (a n*r))) :
    CappedPhysicalLine (μ r) := by
  let ν := μ r
  let b := fun n=>inverseSquare (a n)
  let J := fun n=>depthSupBath (scaledPicard ν (inverseSquare_cap (ha1 n)))
  let D := fun n=>colderScale (b n) (inverseSquare_cap (ha1 n)) (J n)
  let C := depthSupBath J
  have hA0 (n : ℕ) : 0<a n := zero_lt_one.trans_le (ha1 n)
  have hx (n : ℕ) : 0<a n*r := mul_pos (hA0 n) hr
  have hBn (n : ℕ) : 0≤b n := (inverseSquare_cap (ha1 n)).1
  have hJ (n : ℕ) : physicalLineLeast (μ (a n*r))=coldDilate (a n) (J n) :=
    scaledPicard_least_fast_rate (prior r hr) (prior _ (hx n)) hr (ha1 n) (hSize r hr)
  have hJD (n : ℕ) : physicalFreeLineUpdate ν (D n)=J n :=
    fixedAtSlow_of_fastLeast (prior r hr) (prior _ (hx n)) hr (ha1 n) (hSize r hr)
  have hb (n k : ℕ) (hnk : n≤k) : b n≤b k := by
    have hh : (a n)⁻¹≤(a k)⁻¹ := inv_anti₀ (hA0 k) (ha hnk)
    exact mul_le_mul hh hh (inv_nonneg.mpr (hA0 n).le) (inv_nonneg.mpr (hA0 k).le)
  have hJN (n : ℕ) (t : ℝ) : 0≤(J n).val t :=
    depthSupBath_nonneg _ (scaledPicard_nonneg (prior r hr) hr (inverseSquare_cap (ha1 n))) t
  have hJM (t : ℝ) : Monotone (fun n=>(J n).val t) := by
    intro n k hnk
    apply ciSup_le
    intro d
    exact (scaledPicard_mono_loading (prior r hr) hr
      (inverseSquare_cap (ha1 n)) (inverseSquare_cap (ha1 k)) (hb n k hnk) d t).trans
      (le_depthSupBath _ d t)
  have hBack (n : ℕ) : coldDilate (a n)⁻¹ (physicalLineLeast (μ (a n*r)))=J n := by
    rw [hJ n]
    simpa only [inv_inv] using inverse_dilateBath (inv_pos.mpr (hA0 n)) (J n)
  have hJI (n : ℕ) : Integrable (J n).val :=
    hBack n ▸ coldDilate_integrable (inv_pos.mpr (hA0 n)) (hC n).1
  have hJMass (n : ℕ) : lineMass (J n)≤a n := by
    rw [← hBack n,coldDilate_mass _ (inv_pos.mpr (hA0 n)),div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hC n).2 (hA0 n).le).trans_eq (one_mul (a n))
  have hJcap (n : ℕ) : lineMass (J n)≤1 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (lineMass_mono (hJI n) (hJI k) (fun t=>hJM t hk)).trans (hJMass k)
  have hCm := increasing_depth_mass_cap zero_le_one hJN hJM (fun n=>⟨hJI n,hJcap n⟩)
  have hCl (t : ℝ) := depthSupBath_tendsto J t (hJM t)
  have hDl (t : ℝ) : Tendsto (fun n=>(D n).val t) atTop (𝓝 (C.val t)) := by
    have ha' := ht.inv₀ (by norm_num : (1:ℝ)≠0)
    have hB' := ha'.mul ha'
    simpa only [D,colderScale,b,inverseSquare,inv_one,one_mul] using hB'.mul (hCl t)
  have hSuper (t : ℝ) : (physicalFreeLineUpdate ν C).val t≤C.val t := by
    change (⨆ T : ℕ,containedFreeWindowResponse ν C T t)≤C.val t
    apply ciSup_le
    intro T
    by_cases hT : |t|<(T:ℝ)
    · rw [containedFreeWindowResponse,if_pos hT]
      have hLim := freeResponse_limit (μ:=ν) (B:=1) (M:=1) (fun n=>(D n).property.1)
        C.property.1 (fun n=>(D n).property.2) C.property.2 hDl (T:ℝ)
        ((signCoordP 0).mul (signCoordP t)) (fun y=>by
          change |signP y 0*signP y t|≤1
          rw [abs_mul,signUnitP,signUnitP,one_mul])
      apply le_of_tendsto_of_tendsto' hLim (hCl t)
      intro n
      have hb : BddAbove (range fun d : ℕ=>containedFreeWindowResponse ν (D n) d t) := by
        refine ⟨1,?_⟩
        rintro x ⟨d,rfl⟩
        exact (abs_le.mp (containedFreeWindowResponse_abs (D n) d t)).2
      have h := le_ciSup hb T
      change containedFreeWindowResponse ν (D n) T t≤(physicalFreeLineUpdate ν (D n)).val t at h
      rw [containedFreeWindowResponse,if_pos hT,hJD n] at h
      exact h
    · rw [containedFreeWindowResponse,if_neg hT]
      exact (abs_le.mp (C.property.2 t)).1
  have hL := physicalLineLeast_mass_cap_of_super (prior r hr) hr
    (depthSupBath_nonneg J hJN) hCm.1 hSuper
  exact ⟨hL.1,hL.2.trans hCm.2⟩

end SKCold
end
#print axioms SKCold.scaledPicard_actual_fast_rate
#print axioms SKCold.scaledPicard_least_fast_rate
#print axioms SKCold.fixedAtSlow_of_fastLeast
#print axioms SKCold.physical_cap_attains_by_exact_dilation
