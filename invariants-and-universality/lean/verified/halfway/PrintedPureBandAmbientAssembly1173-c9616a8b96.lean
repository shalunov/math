import PrintedPureBandMarkedOrderSum1173
import PrintedPureBandAmbientBank1173
import PrintedPureBandOriginalVariation1173

open Set Filter Function MeasureTheory Topology
open scoped ENNReal Topology Cardinal

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section Zero
variable {I X B : Type*} {Y : I → Type*}
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [∀ i,MeasurableSpace (Y i)]
variable (ν : I → Measure X) (β : ∀ i,Measure (Y i))
variable [∀ i,(ν i).Regular] [∀ i,IsFiniteMeasure (ν i)]

omit [BorelSpace B] in
theorem rawPureMarkedProjection_zero_rows
    (p : X→B) (q : ∀ i,Y i→B) (hp : Continuous p) (hZ : ∀ i,ν i=0)
    (e : ∀ i,RawPureMarkedL1 (ν i) (β i) p (q i)) :
    Nonempty (RawPureMarkedProjection ν β p q hp) := by
  have he0 (ρ : Measure X) (f : X→ℝ) (hρ : ρ=0) : f=ᵐ[ρ]0 := by
    subst ρ
    rw [Filter.EventuallyEq,ae_zero]
    exact Filter.eventually_bot
  have hz (i : I) (a : Lp ℝ 1 (ν i)) : a=0 :=
    Lp.eq_zero_iff_ae_eq_zero.mpr (he0 _ _ (hZ i))
  have hb (i : I) (a : Lp ℝ 1 (β i)) : a=0 := by
    apply (e i).equiv.injective
    rw [map_zero]
    exact hz _ _
  have hsum (a : ∀ i,Lp ℝ 1 (ν i)) : compactDualBandAssembly ν a=0 := by
    simp only [compactDualBandAssembly,show ∀ i,a i=0 from fun i=>hz i _,map_zero,tsum_zero]
  let hP : RawPureDualProjection ν :=
    { P := 0, idempotent := fun _=>rfl
      positive := fun _ _ _ _=>le_refl _
      complement_positive := fun Λ hΛ=>by simpa using hΛ
      contractive := fun Λ=>by
        change ‖(0 : RawPureDual X)‖ ≤ ‖Λ‖
        exact ContinuousLinearMap.opNorm_zero.trans_le (ContinuousLinearMap.opNorm_nonneg Λ)
      fixed_iff := by
        intro Λ
        constructor
        · intro hΛ
          exact ⟨0,by simp,(hsum 0).trans hΛ⟩
        · rintro ⟨a,_,ha⟩
          exact (hsum a).symm.trans ha }
  refine ⟨⟨hP,0,fun _=>⟨0,by simp,(hsum 0).symm⟩,?_,?_,?_,?_⟩⟩
  · intro d
    change ‖(0 : RawPureDual X)‖ = ∑' i,‖d.1 i‖
    simp only [ContinuousLinearMap.opNorm_zero,show ∀ i,d.1 i=0 from fun i=>hb i _,norm_zero,tsum_zero]
  · intro d
    change CompactDualPositive (0 : RawPureDual X) ↔ _
    exact ⟨fun _ i=>le_of_eq (hb i _).symm,fun _ _ _=>le_refl _⟩
  · intro Λ
    change (0 : RawPureDual X)=Λ ↔ ∃ _ : RawPureL1Sum β,(0 : RawPureDual X)=Λ
    exact ⟨fun h=>⟨0,h⟩,fun ⟨_,h⟩=>h⟩
  · intro d C hC
    change 0 = ∑' i,∫ y in q i ⁻¹' C,d.1 i y ∂β i
    have h (i : I) : (∫ y in q i ⁻¹' C,d.1 i y ∂β i)=0 := by
      simp only [hb i _]
      rw [←integral_zero (μ:=(β i).restrict (q i ⁻¹' C)) (G:=ℝ)]
      exact integral_congr_ae ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le
        (Lp.coeFn_zero ℝ 1 (β i)))
    simp only [h,tsum_zero]

#print axioms rawPureMarkedProjection_zero_rows
end Zero

section Original
variable {Ω : Type*} {m n : MeasurableSpace Ω}
variable (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]

local instance rawPureFinalBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) := borel _
local instance rawPureFinalBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

/-- All finite Radon representatives of the original raw charges
extending the fixed restricted base; no metric restriction. -/
def RawPureWholeLift (U : Set Ω) :=
  {ρ : CompactRadonFiniteMeasure (RawPureJoinStone m n) //
    ρ.1.val.map (rawPureStoneBaseMap m n) = (rawPureBaseRadon μ U).1.val}

def rawPureWholeLiftLaw (U : Set Ω) (ρ : RawPureWholeLift (n:=n) μ U) :
    Measure (RawPureJoinStone m n) := ρ.1.1.val

def rawPurePayloadLaw (U : Set Ω) (j : RawPureAllRowIndex) :
    Measure (RawPureBaseCarrier μ U × (j.1.1.out→Bool)) := by
  let _ : IsFiniteMeasure (rawPureBaseCarrierMeasure μ U) := (rawPureBaseCarrierMeasure_spec μ U).1
  exact (rawPureFairProduct (rawPureBaseCarrierMeasure μ U) j.1.1.out).law

def rawPurePayloadMark (U : Set Ω) (j : RawPureAllRowIndex) :
    RawPureBaseCarrier μ U × (j.1.1.out→Bool) → RawPureBaseStone m :=
  fun y=>y.1.1

/-- The range of the signed marked projection. Membership in the
original generated band and purity are tested on the variation,
including for signed sums with no globally disjoint physical carrier. -/
structure RawPureUniversalBand (U : Set Ω) (V : ℕ → Set Ω)
    (hV : ∀ j,RawMS (m ⊔ n) (V j)) where
  ν : RawPureAllRowIndex → CompactRadonFiniteMeasure (RawPureJoinStone m n)
  mass : ∀ j,(ν j).1.val univ=μ U
  singular : Pairwise (fun i j=>(ν i).1.val ⟂ₘ (ν j).1.val)
  tail : ∀ j,(ν j).1.val (rawPureStoneTail V hV)ᶜ=0
  original_marginal : ∀ j,(ν j).1.val.map (rawPureStoneBaseMap m n) = (rawPureBaseRadon μ U).1.val
  rows : ∀ j,RawPureMarkedL1 (ν j).1.val (rawPurePayloadLaw μ U j)
    (rawPureStoneBaseMap m n) (rawPurePayloadMark μ U j)
  projector :
    let _ : ∀ j,(ν j).1.val.Regular := fun j=>(ν j).2
    let _ : ∀ j,IsFiniteMeasure (ν j).1.val := fun j=>(ν j).1.2
    RawPureMarkedProjection (fun j=>(ν j).1.val) (rawPurePayloadLaw μ U)
      (rawPureStoneBaseMap m n) (rawPurePayloadMark μ U) (rawPureStoneBaseMap m n).continuous
  original_pure :
    let _ : ∀ j,(ν j).1.val.Regular := fun j=>(ν j).2
    let _ : ∀ j,IsFiniteMeasure (ν j).1.val := fun j=>(ν j).1.2
    ∀ Λ,projector.project.P Λ=Λ →
      ∃ ρ : CompactRadonFiniteMeasure (RawPureJoinStone m n),
        ρ.1.val=realOrComplexDualModulusMeasure Λ ∧
        CountablyGeneratedAC (rawPureWholeLiftLaw (n:=n) μ U) ρ.1.val ∧
          RawPurePositive (radonRawCharge ρ)

set_option maxHeartbeats 1000000 in
theorem exists_rawPureUniversalBand :
    ∃ P : ℕ → RawOutputFinitePartition n, RawHullRankCofinal (m:=m) μ P ∧
      let U := rawRelativeInfiniteRank (m:=m) μ P (univ : Set Ω)
      ∃ (V : ℕ → Set Ω) (hV : ∀ j,RawMS (m ⊔ n) (V j)),
        Pairwise (Disjoint on V) ∧ (∀ j,V j⊆U) ∧
          (∀ j,rawBaseHull (m:=m) μ (V j)=ᵐ[μ] U) ∧
            Nonempty (RawPureUniversalBand μ U V hV) := by
  classical
  obtain ⟨P,hP,V,hV,hD,hSub,hHull,ν,hMass,hSing,hChart⟩ :=
    exists_rawPurePrintedBank (m:=m) (n:=n) μ
  let U := rawRelativeInfiniteRank (m:=m) μ P (univ : Set Ω)
  let _ : ∀ j,(ν j).1.val.Regular := fun j=>(ν j).2
  let _ : ∀ j,IsFiniteMeasure (ν j).1.val := fun j=>(ν j).1.2
  let E (j : RawPureAllRowIndex) : RawPureMarkedL1 (ν j).1.val (rawPurePayloadLaw μ U j)
      (rawPureStoneBaseMap m n) (rawPurePayloadMark μ U j) :=
    Classical.choice (hChart j).2.2.2
  let p := rawPureStoneBaseMap m n
  let q := rawPurePayloadMark μ U
  have hproj : Nonempty (RawPureMarkedProjection (fun j=>(ν j).1.val)
      (rawPurePayloadLaw μ U) p q p.continuous) := by
    by_cases hpos : μ U=0
    · exact rawPureMarkedProjection_zero_rows _ _ p q p.continuous
        (fun j=>Measure.measure_univ_eq_zero.mp ((hMass j).trans hpos)) E
    · exact rawPureMarkedProjection_of_rows _ _ p q p.continuous hSing
        (fun j h=>hpos ((hMass j).symm.trans (by rw [h]; simp))) E
  obtain ⟨proj⟩ := hproj
  refine ⟨P,hP,V,hV,hD,hSub,hHull,
    ⟨⟨ν,hMass,hSing,fun j=>(hChart j).2.1,fun j=>(hChart j).1,E,proj,?_⟩⟩⟩
  dsimp only
  intro Λ hΛ
  obtain ⟨d,hd,rfl⟩ := (proj.project.fixed_iff Λ).mp hΛ
  let M := realOrComplexDualModulusMeasure (compactDualBandAssembly (fun j=>(ν j).1.val) d)
  obtain ⟨hA,hPure⟩ := rawPureAssembly_variation_original_tail V hV hD ν
    (fun j=>(hChart j).2.1) d hd
  refine ⟨⟨⟨M,(show IsFiniteMeasure M from inferInstance)⟩,(show M.Regular from inferInstance)⟩,
    rfl,?_,hPure⟩
  apply hA.of_generators
  intro j
  exact CountablyGeneratedAC.generator _ (⟨ν j,(hChart j).1⟩ : RawPureWholeLift (n:=n) μ U)

#print axioms exists_rawPureUniversalBand
end Original
end
end InvariantsAndUniversality.MeasureGeometry
