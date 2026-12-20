module
public import SKColdCoverCanonicalJoin
public import SKColdOpenMeshFreePair

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Current SKCold.Winding
open scoped Classical
namespace SKCold

theorem freeWindow_zero_response {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (T s t : ℝ) :
    freeResponse μ T iterZeroBath.val (fun y => signP y s*signP y t)=rho Γ |t-s| := by
  have hv (y : PathP) : freeWeight T iterZeroBath.val y=1 := by
    simp only [freeWeight,freeAction,freePair,internalP,iterZeroBath,mul_zero,zero_mul,
      integral_zero,zero_div,Real.exp_zero]
  rw [←freePriorPair_abs prior s t]
  unfold freeResponse ratioP
  simp only [hv,one_mul,integral_const,probReal_univ,smul_eq_mul,mul_one,div_one]

theorem freeWindow_same_mark_response {μ : Measure PathP} [IsProbabilityMeasure μ]
    (T t : ℝ) (C : ColdIterBath) :
    freeResponse μ T C.val (fun y => signP y t*signP y t)=1 := by
  have hs (y : PathP) : signP y t*signP y t=1 := by
    unfold signP
    cases bitP y t <;> norm_num [sg]
  unfold freeResponse ratioP
  simp only [hs,mul_one]
  exact div_self (freeWeight_pos C.property.1 C.property.2 T).ne'

theorem physicalFreeLineUpdate_pos {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {C : ColdIterBath}
    (hn : ∀ t,0≤C.val t) (t : ℝ) :
    0<(physicalFreeLineUpdate μ C).val t := by
  obtain ⟨T,hT⟩ := exists_nat_gt |t|
  have hh : (0:ℝ)≤(T:ℝ) := Nat.cast_nonneg T
  have ht := abs_lt.mp hT
  have hFn := physicalFreeWindow_pair_mono μ prior hΓ (K:=iterZeroBath) (L:=C)
      (T:=(T:ℝ)) (s:=0) (t:=t) ⟨neg_nonpos.mpr hh,hh⟩ ⟨ht.1.le,ht.2.le⟩
      (fun _ => le_rfl) hn
  rw [freeWindow_zero_response prior] at hFn
  have hB : BddAbove (range fun d : ℕ => containedFreeWindowResponse μ C d t) := by
    refine ⟨1,?_⟩
    rintro x ⟨d,rfl⟩
    exact (abs_le.mp (containedFreeWindowResponse_abs C d t)).2
  have hC : containedFreeWindowResponse μ C T t≤(physicalFreeLineUpdate μ C).val t := le_ciSup hB T
  rw [containedFreeWindowResponse,if_pos hT] at hC
  exact (Real.exp_pos _).trans_le (hFn.trans hC)

theorem physicalFreeLineUpdate_at_zero {μ : Measure PathP} [IsProbabilityMeasure μ]
    (C : ColdIterBath) : (physicalFreeLineUpdate μ C).val 0=1 := by
  apply le_antisymm (abs_le.mp ((physicalFreeLineUpdate μ C).property.2 0)).2
  have hB : BddAbove (range fun d : ℕ => containedFreeWindowResponse μ C d 0) := by
    refine ⟨1,?_⟩
    rintro x ⟨d,rfl⟩
    exact (abs_le.mp (containedFreeWindowResponse_abs C d 0)).2
  have hC : containedFreeWindowResponse μ C 1 0≤(physicalFreeLineUpdate μ C).val 0 := le_ciSup hB 1
  rw [containedFreeWindowResponse,if_pos (by norm_num : |(0:ℝ)|<(1:ℕ)),
    freeWindow_same_mark_response] at hC
  exact hC

theorem physicalCenteredCold_strict_mass_of_weightedCover {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) {C : ColdIterBath}
    (hC : Continuous C.val) (hI : Integrable C.val)
    (he : Function.Even C.val) (hn : ∀ t,0≤C.val t) (hm : AntitoneOn C.val (Ici (0:ℝ)))
    (hFix : ∀ t,(physicalFreeLineUpdate μ C).val t=C.val t)
    (hRaw : OriginalWeightedContinuumCover (μ:=μ) C) :
    (∫ x,physicalCenteredCold prior hΓ β x)<∫ x,C.val x := by
  have hC0 : C.val 0=1 := (hFix 0).symm.trans (physicalFreeLineUpdate_at_zero C)
  have hCβ : 0<C.val β := (physicalFreeLineUpdate_pos prior hΓ hn β).trans_eq (hFix β)
  have hU := physicalCircleDepthSup_upper_from_uncut prior hΓ hβ hI he hn hm
    (periodizedBath_continuous hβ hC hI he hn hm).measurable
    (physicalOriginal_cover_upper_closed prior hΓ hβ hC hI he hn hm hFix hRaw)
  exact physicalCenteredCold_strict_mass prior hΓ hβ hC hI he hn hm hC0 hCβ (fun x _=>hU x)

end SKCold
end
#print axioms SKCold.physicalFreeLineUpdate_pos
#print axioms SKCold.physicalFreeLineUpdate_at_zero
#print axioms SKCold.physicalCenteredCold_strict_mass_of_weightedCover
