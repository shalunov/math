import PrintedPureBandAmbientAssembly1173
import PrintedPureBandSharpness1173
import PrintedPureBandFairHomogeneity1173

open Set Function Filter MeasureTheory Topology
open scoped Cardinal ENNReal Topology

namespace InvariantsAndUniversality.MeasureGeometry
open RelativeFairOrdinals
noncomputable section
universe u

section Payload
variable {Ω : Type u} {m n : MeasurableSpace Ω} (μ : @Measure Ω m)
variable [@IsFiniteMeasure Ω m μ]

local instance rawPurePrintedFinalBorel (A : ConcreteSetAlgebra Ω) :
    MeasurableSpace (RawStoneSpace A) := borel _
local instance rawPurePrintedFinalBorelSpace (A : ConcreteSetAlgebra Ω) :
    BorelSpace (RawStoneSpace A) := ⟨rfl⟩

/-- The claimed Maharam type of every displayed fair product holds on
every nonzero relative restriction, even over an arbitrary base. -/
theorem rawPurePayload_homogeneous (U : Set Ω) (hpos : μ U≠0) (j : RawPureAllRowIndex) :
    RelativelyHomogeneous (rawPurePayloadLaw μ U j)
      (rawPureFairBaseField (RawPureBaseCarrier μ U) j.1.1.out)
        univ (Cardinal.lift.{u} j.1.1) := by
  let β := rawPureBaseCarrierMeasure μ U
  let _ : IsFiniteMeasure β := (rawPureBaseCarrierMeasure_spec μ U).1
  have hβ : β univ≠0 := by
    have hl := congrArg (fun d : Measure (RawPureBaseStone m)=>d univ)
      (rawPureBaseCarrierMeasure_spec μ U).2.2
    change (β.map Subtype.val) univ=(rawPureBaseRadon μ U).1.val univ at hl
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ] at hl
    exact (hl.trans (rawPureBaseRadon_mass μ U)).symm ▸ hpos
  rcases j.1.2.1 with hz|hInf
  · let _ : IsEmpty j.1.1.out :=
      Cardinal.mk_eq_zero_iff.mp ((Cardinal.mk_out _).trans hz)
    simpa only [hz,Cardinal.lift_zero,rawPurePayloadLaw,rawPureFairProduct] using
      (rawPureFair_payload_type_of_empty (I:=j.1.1.out) β hβ)
  · have hInf' : ℵ₀ ≤ #j.1.1.out := (Cardinal.mk_out _).symm ▸ hInf
    simpa only [rawPurePayloadLaw,rawPureFairProduct,Cardinal.mk_out] using
      (rawPureFair_payload_type_of_nonzero_infinite (I:=j.1.1.out) β hβ hInf')

/-- Applied to a literal original measurable event, not a quotient-only
representative, the common marked projection has precisely the
signed readout asserted by each physical summand. -/
theorem rawPureUniversalBand_original_base_readout
    {U : Set Ω} {V : ℕ→Set Ω} {hV : ∀ j,RawMS (m ⊔ n) (V j)}
    (B : RawPureUniversalBand μ U V hV)
    (d : RawPureL1Sum (rawPurePayloadLaw μ U)) (a : (rawSigmaAlgebra m).Event) :
    let _ : ∀ j,(B.ν j).1.val.Regular := fun j=>(B.ν j).2
    let _ : ∀ j,IsFiniteMeasure (B.ν j).1.val := fun j=>(B.ν j).1.2
    B.projector.realize d
      (rawStoneHatIndicator (rawSigmaAlgebra (m ⊔ n)) ⟨a.1,rawPureStoneInclusion m n a.2⟩) =
        ∑' j,∫ y in rawPurePayloadMark μ U j ⁻¹' rawStoneHat (rawSigmaAlgebra m) a,
          d.1 j y∂rawPurePayloadLaw μ U j := by
  let _ : ∀ j,(B.ν j).1.val.Regular := fun j=>(B.ν j).2
  let _ : ∀ j,IsFiniteMeasure (B.ν j).1.val := fun j=>(B.ν j).1.2
  exact B.projector.base_exact d _ (rawStoneHat_isClopen (rawSigmaAlgebra m) a)

theorem rawPureUniversalBand_injective_of_positive
    {U : Set Ω} {V : ℕ→Set Ω} {hV : ∀ j,RawMS (m ⊔ n) (V j)}
    (B : RawPureUniversalBand μ U V hV) (hU : μ U≠0) : Injective B.ν := by
  intro i j h
  by_contra hn
  have hS := B.singular hn
  change (B.ν i).1.val ⟂ₘ (B.ν j).1.val at hS
  rw [←h] at hS
  have hz := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular .rfl hS
  apply hU
  rw [←B.mass i,hz]
  rfl

/-- Theorem 11.7.3, dcbbcc7 Geometry of Measure Extensions, geo:t:pure.
The fixed range is a signed projection band of the original pure
generated band, with exact marked ℓ¹ norm and all displayed physical
fair product types. The same construction includes the zero patch. -/
theorem printed_universal_pure_band_11_7_3 :
    (∃ P : ℕ → RawOutputFinitePartition n, RawHullRankCofinal (m:=m) μ P ∧
      let U := rawRelativeInfiniteRank (m:=m) μ P (univ : Set Ω)
      ∃ (V : ℕ→Set Ω) (hV : ∀ j,RawMS (m ⊔ n) (V j)),
        Pairwise (Disjoint on V) ∧ (∀ j,V j⊆U) ∧
          (∀ j,rawBaseHull (m:=m) μ (V j)=ᵐ[μ] U) ∧
        ∃ B : RawPureUniversalBand μ U V hV, μ U ≠ 0 → Injective B.ν ∧
          ∀ j,RelativelyHomogeneous (rawPurePayloadLaw μ U j)
            (rawPureFairBaseField (RawPureBaseCarrier μ U) j.1.1.out) univ (Cardinal.lift.{u} j.1.1)) ∧
    #RawPureCopyIndex=2^𝔠 ∧
    (RawHullRankCofinal (m:=⊥) rawPureSharpBase rawPureSharpPartition ∧
      rawRelativeInfiniteRank (m:=⊥) rawPureSharpBase rawPureSharpPartition univ = univ) ∧
    (∀ (ν : CompactRadonFiniteMeasure RawPureSharpStone) (b : MeasurableSpace RawPureSharpStone)
      (E : Set RawPureSharpStone), relativeMeasuredType (large:=borel _) ν.1.val b E ≤ 𝔠) ∧
    #(FinitePositiveEventCharge RawPureSharpAlgebra) ≤ 2^𝔠 := by
  refine ⟨?_,rawPureCopyIndex_card,rawPureSharp_infinite_rank,rawPureSharp_type_le,rawPureSharp_charge_card_le⟩
  obtain ⟨P,hP,V,hV,hD,hSub,hHull,⟨B⟩⟩ := exists_rawPureUniversalBand (m:=m) (n:=n) μ
  exact ⟨P,hP,V,hV,hD,hSub,hHull,B,fun hpos=>
    ⟨rawPureUniversalBand_injective_of_positive μ B hpos,rawPurePayload_homogeneous μ _ hpos⟩⟩

#print axioms rawPurePayload_homogeneous
#print axioms rawPureUniversalBand_original_base_readout
#print axioms printed_universal_pure_band_11_7_3

end Payload
end
end InvariantsAndUniversality.MeasureGeometry
