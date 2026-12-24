import PrintedPureBandAmbientRow1173
import PrintedPureBandFullHull1173
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic

open Set Function Filter MeasureTheory Topology
open scoped ENNReal Cardinal

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section AmbientBank
variable {Ω J : Type*} {m n : MeasurableSpace Ω}
variable (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]

local instance rawPureBankBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) := borel _
local instance rawPureBankBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

/-- All payload types are physically hosted at once. An injective
continuum-column tag separates every pair of laws, within or across
the prescribed payload types; no simultaneous spatial partition of
an uncountable family of original events is asserted. -/
theorem exists_rawPureAmbientMarkedBank (V : ℕ → Set Ω)
    (hV : ∀ j, RawMS (m ⊔ n) (V j)) (hDj : Pairwise (Disjoint on V))
    {U : Set Ω} (hU : RawMS m U) (hVU : ∀ j, V j ⊆ U)
    (hHull : ∀ j, rawBaseHull (m := m) μ (V j) =ᵐ[μ] U)
    (I : J → Type*) (axes : ∀ j, I j ↪ RawPureCubeColumn)
    (code : J ↪ (RawPureCubeColumn → Bool)) :
    let _ : IsFiniteMeasure (rawPureBaseCarrierMeasure μ U) := (rawPureBaseCarrierMeasure_spec μ U).1
    let β (j : J) := (rawPureFairProduct (rawPureBaseCarrierMeasure μ U) (I j)).law
    ∃ ν : J → CompactRadonFiniteMeasure (RawPureJoinStone m n),
      (∀ j, (ν j).1.val univ = μ U) ∧
      Pairwise (fun i j=> (ν i).1.val ⟂ₘ (ν j).1.val) ∧
      ∀ j, (ν j).1.val.map (rawPureStoneBaseMap m n) = (rawPureBaseRadon μ U).1.val ∧
        (ν j).1.val (rawPureStoneTail V hV)ᶜ = 0 ∧
        RawPurePositive (radonRawCharge (ν j)) ∧
        Nonempty (RawPureMarkedL1 (ν j).1.val (β j) (rawPureStoneBaseMap m n)
          (fun y : RawPureBaseCarrier μ U × (I j→Bool)=>y.1.1)) := by
  classical
  dsimp only
  obtain ⟨A,hA⟩ := exists_rawPureCubeMatrix
  let tag := rawPureColumnPrefixEmbedding false
  let pay (j : J) := (axes j).trans (rawPureColumnPrefixEmbedding true)
  have hSep (j : J) (a : RawPureCubeColumn) (b : I j) : tag a ≠ pay j b :=
    rawPureColumnPrefix_disjoint a (axes j b)
  choose ν hm hT hTag hp hL using fun j=>
    exists_rawPureAmbientMarkedRow μ V hV hDj hU hVU hHull A hA tag (pay j) (code j) (hSep j)
  have hM (j : J) : (ν j).1.val univ = μ U := by
    have e := congrArg (fun ρ : Measure (RawPureBaseStone m)=>ρ univ) (hm j)
    rw [Measure.map_apply (rawPureStoneBaseMap m n).continuous.measurable MeasurableSet.univ,
      Set.preimage_univ] at e
    exact e.trans (rawPureBaseRadon_mass μ U)
  refine ⟨ν,hM,?_,fun j=>⟨hm j,hT j,hp j,hL j⟩⟩
  intro i j hij
  let C := rawPureStoneTag V hV A tag (code j)
  have hC : IsClosed C := rawPureStoneTag_closed V hV A tag _
  have hNe : code i ≠ code j := fun h=>hij (code.injective h)
  exact ⟨C,hC.measurableSet,measure_mono_null
    (fun _ h h' => Set.disjoint_left.mp (rawPureStoneTag_disjoint V hV A tag hNe) h' h)
    (hTag i),hTag j⟩

#print axioms exists_rawPureAmbientMarkedBank
end AmbientBank

section PrintedIndices

def RawPureTypeIndex : Type 1 :=
  {κ : Cardinal.{0} // (κ = 0 ∨ ℵ₀ ≤ κ) ∧ κ ≤ #RawPureCubeColumn}

abbrev RawPureCopyIndex := RawPureCubeColumn → Bool
abbrev RawPureAllRowIndex := RawPureTypeIndex × RawPureCopyIndex

theorem rawPureColumn_card : #RawPureCubeColumn = 𝔠 := by
  simpa only [Cardinal.mk_arrow,Cardinal.mk_bool,Cardinal.mk_nat,Cardinal.lift_id,Cardinal.lift_uzero] using
    (Cardinal.two_power_aleph0 : (2 : Cardinal.{0})^ℵ₀ = 𝔠)

theorem rawPureCopyIndex_card : #RawPureCopyIndex = 2^𝔠 := by
  rw [show RawPureCopyIndex = (RawPureCubeColumn → Bool) from rfl,
    Cardinal.mk_arrow,Cardinal.mk_bool,rawPureColumn_card]
  simp

theorem rawPureTypeIndex_card_le : #RawPureTypeIndex ≤ 𝔠 := by
  let f (κ : RawPureTypeIndex) : Set.Iic (Cardinal.ord (𝔠 : Cardinal.{0})) :=
    ⟨κ.1.ord,Cardinal.ord_le_ord.mpr (show κ.1≤(𝔠 : Cardinal.{0}) by rw [←rawPureColumn_card]; exact κ.2.2)⟩
  have hf : Injective f := by
    intro κ τ h
    apply Subtype.ext
    apply Cardinal.ord_injective
    exact congrArg (fun x : Set.Iic (Cardinal.ord (𝔠 : Cardinal.{0})) => x.1) h
  apply (Cardinal.mk_le_of_injective hf).trans
  rw [←Set.Iio_succ_eq_Iic,Cardinal.mk_Iio_ordinal,Order.succ_eq_add_one,
    Ordinal.card_add_one,Cardinal.card_ord,Cardinal.lift_add,Cardinal.lift_continuum,Cardinal.lift_one]
  rw [Cardinal.add_eq_max Cardinal.aleph0_le_continuum,max_eq_left
    (by exact ((show (1 : Cardinal.{1}) ≤ ℵ₀ from Cardinal.natCast_le_aleph0 (n:=1)).trans
      Cardinal.aleph0_le_continuum))]

theorem rawPureAllRowIndex_card : #RawPureAllRowIndex = 2^𝔠 := by
  have hC : 𝔠 ≤ 2^𝔠 := (Cardinal.cantor 𝔠).le
  have hInf : ℵ₀ ≤ 2^𝔠 := Cardinal.aleph0_le_continuum.trans hC
  rw [show RawPureAllRowIndex = (RawPureTypeIndex × RawPureCopyIndex) from rfl,Cardinal.mk_prod,
    rawPureCopyIndex_card,Cardinal.lift_uzero,Cardinal.lift_two_power,Cardinal.lift_continuum,
    Cardinal.mul_eq_max_of_aleph0_le_right ?_ hInf,max_eq_right]
  · exact rawPureTypeIndex_card_le.trans hC
  · exact Cardinal.mk_ne_zero_iff.mpr ⟨⟨0,Or.inl rfl,zero_le⟩⟩

noncomputable def rawPurePrintedCode : RawPureAllRowIndex ↪ RawPureCopyIndex :=
  Classical.choice (Cardinal.lift_mk_le'.mp (by
    rw [rawPureAllRowIndex_card,rawPureCopyIndex_card,Cardinal.lift_uzero,Cardinal.lift_two_power,
      Cardinal.lift_continuum]))

noncomputable def rawPurePrintedPayload (j : RawPureAllRowIndex) : j.1.1.out ↪ RawPureCubeColumn :=
  Classical.choice ((Cardinal.le_def _ _).mp (by rw [Cardinal.mk_out]; exact j.1.2.2))

#print axioms rawPureAllRowIndex_card
#print axioms rawPurePrintedCode
end PrintedIndices

section PrintedBank
variable {Ω : Type*} {m n : MeasurableSpace Ω}
variable (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]

local instance rawPurePrintedBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) := borel _
local instance rawPurePrintedBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

/-- Simultaneous realization of the entire printed type-and-copy
roster on the intrinsic infinite rank patch. This is the physical
row bank; the common signed projection and sharpness are separate. -/
theorem exists_rawPurePrintedBank :
    ∃ P : ℕ → RawOutputFinitePartition n, RawHullRankCofinal (m := m) μ P ∧
    let U := rawRelativeInfiniteRank (m := m) μ P (univ : Set Ω)
    let _ : IsFiniteMeasure (rawPureBaseCarrierMeasure μ U) := (rawPureBaseCarrierMeasure_spec μ U).1
    let β (j : RawPureAllRowIndex) := (rawPureFairProduct (rawPureBaseCarrierMeasure μ U) j.1.1.out).law
    ∃ (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j)), Pairwise (Disjoint on V) ∧
      (∀ j, V j ⊆ U) ∧ (∀ j, rawBaseHull (m := m) μ (V j) =ᵐ[μ] U) ∧
      ∃ ν : RawPureAllRowIndex → CompactRadonFiniteMeasure (RawPureJoinStone m n),
        (∀ j, (ν j).1.val univ = μ U) ∧
        Pairwise (fun i j=> (ν i).1.val ⟂ₘ (ν j).1.val) ∧
        ∀ j, (ν j).1.val.map (rawPureStoneBaseMap m n) = (rawPureBaseRadon μ U).1.val ∧
          (ν j).1.val (rawPureStoneTail V hV)ᶜ = 0 ∧
          RawPurePositive (radonRawCharge (ν j)) ∧
          Nonempty (RawPureMarkedL1 (ν j).1.val (β j) (rawPureStoneBaseMap m n)
            (fun y : RawPureBaseCarrier μ U × (j.1.1.out→Bool)=>y.1.1)) := by
  obtain ⟨P,hP,hU,V,hV,hD,hSub,hHull⟩ := exists_rawHullInfinitePatch_full_sequence (m := m) (n := n) μ
  exact ⟨P,hP,V,hV,hD,hSub,hHull,
    exists_rawPureAmbientMarkedBank μ V hV hD hU hSub hHull
      (fun j=>j.1.1.out) rawPurePrintedPayload rawPurePrintedCode⟩

#print axioms exists_rawPurePrintedBank
end PrintedBank


end
end InvariantsAndUniversality.MeasureGeometry
