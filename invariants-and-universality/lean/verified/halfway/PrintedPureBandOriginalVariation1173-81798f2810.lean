import PrintedDalesPlebanekCompactDual
import PrintedPureBandTailPurity1173

open Set Filter Function MeasureTheory Topology
open scoped ENNReal Topology

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section SumModulus
variable {X I : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable (ν : I → Measure X) [∀ i, (ν i).Regular] [∀ i, IsFiniteMeasure (ν i)]

/-- Positive measure used to dominate the variation of an arbitrary
summable signed density family. -/
def rawPureDensityAbs (d : ∀ i,Lp ℝ 1 (ν i)) (i : I) : Measure X :=
  (ν i).withDensity (fun x=>ENNReal.ofReal ‖d i x‖)

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] [∀ i,(ν i).Regular] [∀ i,IsFiniteMeasure (ν i)] in
theorem rawPureDensityAbs_mass (d : ∀ i,Lp ℝ 1 (ν i)) (i : I) :
    rawPureDensityAbs ν d i univ = ENNReal.ofReal ‖d i‖ := by
  rw [rawPureDensityAbs,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp only [ofReal_norm]
  rw [←ofReal_integral_norm_eq_lintegral_enorm (L1.integrable_coeFn (d i))]
  simpa only [ofReal_norm] using congrArg ENNReal.ofReal (L1.norm_eq_integral_norm (d i)).symm

omit [∀ i,(ν i).Regular] in
theorem rawPureDensityAbs_regularSum (d : ∀ i,Lp ℝ 1 (ν i))
    (hd : Summable (fun i=>‖d i‖))
    (hR : ∀ i,(ν i).Regular) :
    IsFiniteMeasure (Measure.sum (rawPureDensityAbs ν d)) ∧
      (Measure.sum (rawPureDensityAbs ν d)).Regular := by
  let M := rawPureDensityAbs ν d
  let _ : ∀ i, IsFiniteMeasure (M i) := fun i=>⟨by rw [rawPureDensityAbs_mass]; exact ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure (Measure.sum M) := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [M,rawPureDensityAbs_mass]
    exact hd.tsum_ofReal_lt_top⟩
  let _ : ∀ i, (M i).Regular :=
    fun i=>by
      let _ : (ν i).Regular := hR i
      exact ordinary_finite_regular_of_ac (withDensity_absolutelyContinuous (ν i) _)
  let _ : Measure.InnerRegular (Measure.sum M) := inferInstance
  let _ : Measure.OuterRegular (Measure.sum M) := inferInstance
  exact ⟨inferInstance,⟨fun _ hs _ hr=>Measure.InnerRegular.innerRegular hs.measurableSet _ hr⟩⟩

omit [T2Space X] [CompactSpace X] [BorelSpace X] [∀ i,(ν i).Regular] [∀ i,IsFiniteMeasure (ν i)] in
theorem rawPureDensityAbs_integral (d : ∀ i,Lp ℝ 1 (ν i)) (i : I) (g : C(X,ℝ)) :
    ∫ x,g x∂rawPureDensityAbs ν d i = ∫ x,‖d i x‖*g x∂ν i := by
  rw [rawPureDensityAbs,integral_withDensity_eq_integral_toReal_smul₀
    ((Lp.aestronglyMeasurable (d i)).norm.aemeasurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul]

theorem rawPureAssembly_modulus_le (d : ∀ i,Lp ℝ 1 (ν i))
    (hd : Summable (fun i=>‖d i‖)) :
    realOrComplexDualModulusMeasure (compactDualBandAssembly ν d) ≤
      Measure.sum (rawPureDensityAbs ν d) := by
  let M := rawPureDensityAbs ν d
  have ⟨hMF,hMR⟩ := rawPureDensityAbs_regularSum ν d hd (fun _=>inferInstance)
  let _ : IsFiniteMeasure (Measure.sum M) := hMF
  let _ : (Measure.sum M).Regular := hMR
  let Λ := compactDualBandAssembly ν d
  have h := Phi27.radonMeasure_le_of_unitTests (realOrComplexDualModulusMeasure Λ)
    (Measure.sum M) (show (0:ℝ)≤1 from zero_le_one)
  simp only [ENNReal.ofReal_one,one_smul,one_mul] at h
  apply h
  intro g hg
  have hg' : 0≤g := hg
  rw [realOrComplexDualModulusMeasure_integral Λ hg']
  apply csSup_le (realDualTestValues_nonempty Λ hg')
  rintro _ ⟨f,hf,rfl⟩
  change Λ f ≤ ∫ x,g x∂Measure.sum M
  have hs := (ContinuousLinearMap.apply ℝ ℝ f).hasSum
    (compactDualBandAssembly_summable ν d hd).hasSum
  have hs' := hasSum_integral_measure (μ:=M)
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g) :
      Integrable g (Measure.sum M))
  have hle (i : I) : compactRadonDensityIsometry (ν i) (d i) f ≤ ∫ x,g x∂M i := by
    change (∫ x,d i x*f x∂ν i) ≤ _
    rw [rawPureDensityAbs_integral]
    have hi := L1.integrable_coeFn (d i)
    apply integral_mono
      (hi.mul_bdd f.continuous.aestronglyMeasurable (.of_forall fun x=>f.norm_coe_le_norm x))
      (hi.norm.mul_bdd g.continuous.aestronglyMeasurable (.of_forall fun x=>g.norm_coe_le_norm x))
    intro x
    calc
      d i x * f x ≤ |d i x * f x| := le_abs_self _
      _ = ‖d i x‖ * ‖f x‖ := by rw [abs_mul, Real.norm_eq_abs,Real.norm_eq_abs]
      _ ≤ ‖d i x‖ * g x := mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)
  change (ContinuousLinearMap.apply ℝ ℝ f) (compactDualBandAssembly ν d) ≤ _
  unfold compactDualBandAssembly
  rw [←hs.tsum_eq,←hs'.tsum_eq]
  exact Summable.tsum_le_tsum hle hs.summable hs'.summable

theorem rawPureAssembly_generated (d : ∀ i,Lp ℝ 1 (ν i))
    (hd : Summable (fun i=>‖d i‖)) :
    CountablyGeneratedAC ν (realOrComplexDualModulusMeasure (compactDualBandAssembly ν d)) := by
  classical
  let J := Function.support (fun i=>‖d i‖)
  refine ⟨J,hd.countable_support,?_⟩
  refine (Measure.absolutelyContinuous_of_le (rawPureAssembly_modulus_le ν d hd)).trans ?_
  refine Measure.AbsolutelyContinuous.mk fun E hEm hE=>?_
  have hE' (i : J) : ν i E=0 :=
    le_antisymm (((Measure.le_iff'.mp (Measure.le_sum (fun k : J=>ν k) i)) E).trans_eq hE) bot_le
  rw [Measure.sum_apply _ hEm,ENNReal.tsum_eq_zero]
  intro i
  by_cases hi : i∈J
  · exact withDensity_absolutelyContinuous _ _ (hE' ⟨i,hi⟩)
  · have hz : d i=0 := norm_eq_zero.mp (not_not.mp hi)
    have hν0 : rawPureDensityAbs ν d i = 0 := Measure.measure_univ_eq_zero.mp (by
      rw [rawPureDensityAbs_mass,hz,norm_zero,ENNReal.ofReal_zero])
    simp [hν0]

#print axioms rawPureAssembly_modulus_le
#print axioms rawPureAssembly_generated
end SumModulus

section OriginalTail
variable {Ω I : Type*} {m n : MeasurableSpace Ω}
local instance rawPureSignedBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) := borel _
local instance rawPureSignedBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

set_option maxHeartbeats 800000 in
/-- The variation of every signed vector in the constructed band,
not just each individual row, defines a pure charge on the original
σ-join. Its variation is dominated in the actual generated band. -/
theorem rawPureAssembly_variation_original_tail (V : ℕ → Set Ω)
    (hV : ∀ j,RawMS (m ⊔ n) (V j)) (hD : Pairwise (Disjoint on V))
    (ν : I → CompactRadonFiniteMeasure (RawPureJoinStone m n))
    (hT : ∀ i,(ν i).1.val (rawPureStoneTail V hV)ᶜ = 0)
    (d : ∀ i,Lp ℝ 1 (ν i).1.val) (hs : Summable (fun i=>‖d i‖)) :
    let _ : ∀ i,(ν i).1.val.Regular := fun i=>(ν i).2
    let _ : ∀ i,IsFiniteMeasure (ν i).1.val := fun _=>inferInstance
    let M := realOrComplexDualModulusMeasure (compactDualBandAssembly (fun i=>(ν i).1.val) d)
    CountablyGeneratedAC (fun i=>(ν i).1.val) M ∧
      RawPurePositive (radonRawCharge (⟨⟨M,(show IsFiniteMeasure M from inferInstance)⟩,(show M.Regular from inferInstance)⟩ :
        CompactRadonFiniteMeasure (RawPureJoinStone m n))) := by
  let _ : ∀ i,(ν i).1.val.Regular := fun i=>(ν i).2
  let _ : ∀ i,IsFiniteMeasure (ν i).1.val := fun _=>inferInstance
  let M := realOrComplexDualModulusMeasure (compactDualBandAssembly (fun i=>(ν i).1.val) d)
  have hAC : CountablyGeneratedAC (fun i=>(ν i).1.val) M := rawPureAssembly_generated _ d hs
  refine ⟨hAC,rawPurePositive_of_stoneTail_carried V hV hD _ ?_⟩
  obtain ⟨J,_,hj⟩ := hAC
  apply hj
  rw [Measure.sum_apply _ ((rawPureStoneTail_closed V hV).measurableSet.compl),ENNReal.tsum_eq_zero]
  exact fun j=>hT j.1

#print axioms rawPureAssembly_variation_original_tail
end OriginalTail
end
end InvariantsAndUniversality.MeasureGeometry
