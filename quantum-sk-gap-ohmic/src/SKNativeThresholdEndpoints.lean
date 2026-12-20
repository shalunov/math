module
public import SKNativeThresholdCap
public import SKColdPhysicalLinePositive
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal
namespace SKCold

theorem temporalExp_integral {a : ℝ} (ha : 0<a) :
    Integrable (fun t : ℝ=>Real.exp (-a*|t|)) ∧
    (∫ t : ℝ, Real.exp (-a*|t|))=2/a := by
  let F := fun t : ℝ=>Real.exp (-a*|t|)
  have ho (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : F x=Real.exp (-a*x) := by
    change Real.exp (-a*|x|)=_
    rw [abs_of_pos (mem_Ioi.mp hx)]
  have hc (x : ℝ) (hx : x ∈ Iic (0:ℝ)) : F x=Real.exp (a*x) := by
    change Real.exp (-a*|x|)=_
    rw [abs_of_nonpos (mem_Iic.mp hx),neg_mul_neg]
  have hO := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun
    (fun x hx=>(ho x hx).symm) measurableSet_Ioi
  have hC := (integrableOn_exp_mul_Iic ha 0).congr_fun
    (fun x hx=>(hc x hx).symm) measurableSet_Iic
  have hI : Integrable F := by
    simpa only [Ioi_union_Iic,integrableOn_univ] using hO.union hC
  refine ⟨hI,?_⟩
  change (∫ t,F t)=2/a
  rw [← integral_add_compl measurableSet_Ioi hI,compl_Ioi,
    setIntegral_congr_fun measurableSet_Ioi ho,setIntegral_congr_fun measurableSet_Iic hc,
    integral_exp_mul_Ioi (neg_neg_of_pos ha),integral_exp_mul_Iic ha]
  simp only [mul_zero,Real.exp_zero,neg_div_neg_eq]
  ring

def ordinaryFreeLine (Γ : ℝ) (hΓ : 0<Γ) : ColdIterBath :=
  ⟨fun t=>Marked.rho Γ |t|,by unfold Marked.rho; fun_prop,
    fun t=>by
      change |Real.exp (-2*Γ*|t|)|≤1
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))⟩

theorem ordinaryFreeLine_nonneg {Γ : ℝ} (hΓ : 0<Γ) (t : ℝ) :
    0≤(ordinaryFreeLine Γ hΓ).val t := (Real.exp_pos _).le

theorem ordinaryFreeLine_mass {Γ : ℝ} (hΓ : 0<Γ) :
    Integrable (ordinaryFreeLine Γ hΓ).val ∧ lineMass (ordinaryFreeLine Γ hΓ)=1/Γ := by
  have h2 : 0<2*Γ := by positivity
  obtain ⟨hI,hM⟩ := temporalExp_integral h2
  have he : (ordinaryFreeLine Γ hΓ).val=(fun t : ℝ=>Real.exp (-(2*Γ)*|t|)) := by
    funext t
    simp only [ordinaryFreeLine,Marked.rho,neg_mul]
  refine ⟨he.symm ▸ hI,?_⟩
  rw [lineMass,he,hM]
  field_simp

theorem physicalFreeLineUpdate_zero {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) :
    physicalFreeLineUpdate μ iterZeroBath=ordinaryFreeLine Γ hΓ := by
  apply Subtype.ext
  funext t
  change (⨆ T : ℕ,containedFreeWindowResponse μ iterZeroBath T t)=Marked.rho Γ |t|
  have hB : BddAbove (range fun T : ℕ=>containedFreeWindowResponse μ iterZeroBath T t) := by
    refine ⟨1,?_⟩
    rintro x ⟨T,rfl⟩
    exact (abs_le.mp (containedFreeWindowResponse_abs iterZeroBath T t)).2
  apply le_antisymm
  · apply ciSup_le
    intro T
    by_cases hT : |t|<(T:ℝ)
    · simp only [containedFreeWindowResponse,if_pos hT,freeWindow_zero_response prior,sub_zero,le_refl]
    · rw [containedFreeWindowResponse,if_neg hT]
      exact (by norm_num : (-1:ℝ)≤0).trans (Real.exp_pos _).le
  · obtain ⟨T,hT⟩ := exists_nat_gt |t|
    have h := le_ciSup hB T
    simpa only [containedFreeWindowResponse,if_pos hT,freeWindow_zero_response prior,sub_zero] using h

theorem physicalFreeLineUpdate_ge_free {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {K : ColdIterBath}
    (hn : ∀ t,0≤K.val t) (t : ℝ) :
    (ordinaryFreeLine Γ hΓ).val t≤(physicalFreeLineUpdate μ K).val t := by
  rw [← physicalFreeLineUpdate_zero prior hΓ]
  exact physicalFreeLineUpdate_mono prior hΓ (fun _=>le_rfl) hn t

theorem physical_no_cap_below_free_rate {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hBelow : Γ<1) :
    ¬CappedPhysicalLine μ := by
  rintro ⟨hI,hC⟩
  have h := lineMass_mono (ordinaryFreeLine_mass hΓ).1 hI
    (fun t=>by
      have h := physicalFreeLineUpdate_ge_free prior hΓ (physicalLineLeast_nonneg prior hΓ) t
      rwa [physicalLineLeast_fixed prior hΓ] at h)
  rw [(ordinaryFreeLine_mass hΓ).2] at h
  have h' := (div_le_iff₀ hΓ).mp (h.trans hC)
  linarith

/-- R102 (eq:sklt-current) after fixed-bath centered circle L¹
    convergence and dominated unfolding of the marked temporal loss. -/
def EnhancedLineInverse (μ : Measure PathP) [IsProbabilityMeasure μ] (Γ : ℝ) : Prop :=
  ∀ K : ColdIterBath, (∀ t,0≤K.val t) → Integrable K.val → lineMass K≤1 →
    let G := physicalFreeLineUpdate μ K
    Integrable G.val ∧
    Γ-lineMass K+(∫ t,K.val t*Real.exp (-(4*Γ)*|t|))≤(lineMass G)⁻¹

/-- Exact 613/570 invariant at the rational source test rate 19/10.
    The temporal loss is evaluated here using the ordinary physical clock. -/
theorem physical_upper_rate_invariant {μ : Measure PathP} [IsProbabilityMeasure μ]
    (prior : RateP (19/10) μ) (hRow : EnhancedLineInverse μ (19/10))
    {K : ColdIterBath}
    (hF : ∀ t,(ordinaryFreeLine (19/10) (by norm_num)).val t≤K.val t)
    (hI : Integrable K.val) (hM : lineMass K≤1) :
    let G := physicalFreeLineUpdate μ K
    Integrable G.val ∧ lineMass G≤(570/613 : ℝ) := by
  have hΓ : (0:ℝ)<19/10 := by norm_num
  let G := physicalFreeLineUpdate μ K
  have hn (t : ℝ) : 0≤K.val t := (ordinaryFreeLine_nonneg hΓ t).trans (hF t)
  have h := hRow K hn hI hM
  have hW : Integrable (fun t=>K.val t*Real.exp (-(4*(19/10:ℝ))*|t|)) := by
    refine hI.mono' (K.property.1.mul (by fun_prop)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun t=>?_ 
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn t) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (hn t) (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t]))
  have he (t : ℝ) :
      Real.exp (-(6*(19/10:ℝ))*|t|)=(ordinaryFreeLine (19/10) hΓ).val t*
        Real.exp (-(4*(19/10:ℝ))*|t|) := by
    change Real.exp (-(6*(19/10:ℝ))*|t|)=Real.exp (-2*(19/10:ℝ)*|t|)*
      Real.exp (-(4*(19/10:ℝ))*|t|)
    rw [←Real.exp_add]
    congr 1
    ring
  have hE := temporalExp_integral (show 0<6*(19/10:ℝ) by norm_num)
  have hL : 2/(6*(19/10:ℝ))≤∫ t,K.val t*Real.exp (-(4*(19/10:ℝ))*|t|) := by
    rw [← hE.2]
    exact integral_mono hE.1 hW (fun t=>by
      rw [he]
      exact mul_le_mul_of_nonneg_right (hF t) (Real.exp_pos _).le)
  have hG0 : 0<lineMass G := by
    have hG := lineMass_mono (ordinaryFreeLine_mass hΓ).1 h.1
      (physicalFreeLineUpdate_ge_free prior hΓ hn)
    rw [(ordinaryFreeLine_mass hΓ).2] at hG
    exact (div_pos one_pos hΓ).trans_le hG
  have hC : (613/570:ℝ)≤(lineMass G)⁻¹ := by
    have hr := h.2
    change (19/10:ℝ)-lineMass K+(∫ t,K.val t*Real.exp (-(4*(19/10:ℝ))*|t|))≤(lineMass G)⁻¹ at hr
    linarith [hr, hL]
  refine ⟨h.1,?_⟩
  rw [inv_eq_one_div] at hC
  change lineMass G≤570/613
  linarith only [(le_div_iff₀ hG0).mp hC]

theorem physical_mass_at_upper_test_rate {μ : Measure PathP} [IsProbabilityMeasure μ]
    (prior : RateP (19/10) μ) (hRow : EnhancedLineInverse μ (19/10)) :
    Integrable (physicalLineLeast μ).val ∧ lineMass (physicalLineLeast μ)≤570/613 := by
  have hΓ : (0:ℝ)<19/10 := by norm_num
  let F := physicalFreeLineIter μ
  have h1 : F 1=ordinaryFreeLine (19/10) hΓ := physicalFreeLineUpdate_zero prior hΓ
  have hAll (n : ℕ) :
      Integrable (F (n+1)).val ∧ lineMass (F (n+1))≤570/613 ∧
      ∀ t,(ordinaryFreeLine (19/10) hΓ).val t≤(F (n+1)).val t := by
    induction n with
    | zero =>
      rw [Nat.zero_add,h1]
      exact ⟨(ordinaryFreeLine_mass hΓ).1,by rw [(ordinaryFreeLine_mass hΓ).2]; norm_num,
        fun _=>le_rfl⟩
    | succ n ih =>
      have h := physical_upper_rate_invariant prior hRow ih.2.2 ih.1 (ih.2.1.trans (by norm_num))
      exact ⟨h.1,h.2,
        physicalFreeLineUpdate_ge_free prior hΓ (physicalFreeLineIter_nonneg prior hΓ (n+1))⟩
  apply physicalLineLeast_mass_cap_of_depth prior hΓ (by norm_num)
  intro n
  cases n with
  | zero => exact ⟨integrable_zero _ _ _,by norm_num [lineMass,physicalFreeLineIter,iterZeroBath]⟩
  | succ n => exact ⟨(hAll n).1,(hAll n).2.1⟩

theorem physical_cap_at_upper_test_rate {μ : Measure PathP} [IsProbabilityMeasure μ]
    (prior : RateP (19/10) μ) (hRow : EnhancedLineInverse μ (19/10)) :
    CappedPhysicalLine μ := by
  have h := physical_mass_at_upper_test_rate prior hRow
  exact ⟨h.1,h.2.trans (by norm_num)⟩

end SKCold
end
#print axioms SKCold.temporalExp_integral
#print axioms SKCold.physicalFreeLineUpdate_zero
#print axioms SKCold.physical_no_cap_below_free_rate
#print axioms SKCold.physical_upper_rate_invariant
#print axioms SKCold.physical_mass_at_upper_test_rate
#print axioms SKCold.physical_cap_at_upper_test_rate
