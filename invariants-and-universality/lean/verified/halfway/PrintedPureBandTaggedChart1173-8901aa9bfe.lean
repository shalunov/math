import PrintedPureBandTailPurity1173
import PrintedPureBandFairProduct1173

open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal
open InvariantsAndUniversality.MeasureExtensions

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section DisjointTags
variable {T I : Type*}

def rawPureColumnPrefix (b : Bool) (c : RawPureCubeColumn) : RawPureCubeColumn
  | 0 => b
  | j+1 => c j

def rawPureColumnPrefixEmbedding (b : Bool) : RawPureCubeColumn ↪ RawPureCubeColumn :=
  ⟨rawPureColumnPrefix b,fun _ _ e=>funext fun j=>congrFun e (j+1)⟩

theorem rawPureColumnPrefix_disjoint (x y : RawPureCubeColumn) :
    rawPureColumnPrefixEmbedding false x ≠ rawPureColumnPrefixEmbedding true y := by
  intro h
  exact Bool.false_ne_true (congrFun h 0)

theorem exists_rawPureExtendTagPayload (t : T ↪ RawPureCubeColumn) (e : I ↪ RawPureCubeColumn)
    (hSep : ∀ a b, t a ≠ e b) (z : T → Bool) (w : I → Bool) :
    ∃ f : RawPureCubeColumn → Bool, (∀ a, f (t a) = z a) ∧ (∀ b, f (e b) = w b) := by
  classical
  let f (c : RawPureCubeColumn) : Bool :=
    if h : ∃ a, t a = c then z (Classical.choose h)
    else if k : ∃ b, e b = c then w (Classical.choose k) else false
  refine ⟨f,?_,?_⟩
  · intro a
    have h : ∃ b, t b = t a := ⟨a,rfl⟩
    simp only [f,dite_eq_left h,t.injective (Classical.choose_spec h)]
  · intro b
    have h : ¬∃ a, t a = e b := fun ⟨a,ha⟩=>hSep a b ha
    have k : ∃ a, e a = e b := ⟨b,rfl⟩
    simp only [f,dite_eq_right h,dite_eq_left k,e.injective (Classical.choose_spec k)]

end DisjointTags

section TaggedTailMap
variable {Ω I T : Type*} {m n : MeasurableSpace Ω}

local instance rawPureTaggedBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) := borel _
local instance rawPureTaggedBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

variable (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]

abbrev RawPureBaseCarrier (U : Set Ω) :=
  ↥(rawPureClosedCarrier ((rawPureBaseRadon μ U).1 : Measure (RawPureBaseStone m)))

noncomputable def rawPureTaggedStoneDomain (U : Set Ω)
    (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j))
    (A : ℕ → RawPureCubeColumn → Bool) (tags : T ↪ RawPureCubeColumn) (t : T → Bool) :
    Set (RawPureJoinStone m n) :=
  rawPureStoneCubeDomain μ U V hV ∩ rawPureStoneTag V hV A tags t

theorem rawPureTaggedStoneDomain_closed (U : Set Ω)
    (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j))
    (A : ℕ → RawPureCubeColumn → Bool) (tags : T ↪ RawPureCubeColumn) (t : T → Bool) :
    IsClosed (rawPureTaggedStoneDomain μ U V hV A tags t) :=
  (rawPureStoneCubeDomain_closed μ U V hV).inter (rawPureStoneTag_closed V hV A tags t)

/-- For a fixed tag, this map retains the original base and every
requested payload bit while discarding the other column readings. -/
noncomputable def rawPureTaggedStoneMap (U : Set Ω)
    (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j))
    (A : ℕ → RawPureCubeColumn → Bool) (tags : T ↪ RawPureCubeColumn) (t : T → Bool)
    (payload : I ↪ RawPureCubeColumn) :
    C(↥(rawPureTaggedStoneDomain μ U V hV A tags t),RawPureBaseCarrier μ U × (I→Bool)) := by
  let X := ↥(rawPureTaggedStoneDomain μ U V hV A tags t)
  let f := rawPureStoneCubeReadout V hV A
  have h : Continuous (fun x : X=>f x.1) := f.continuous.comp continuous_subtype_val
  exact ⟨fun x=>(⟨(f x.1).1,x.2.1.2⟩,fun j=>(f x.1).2 (payload j)),
    (h.fst.subtype_mk _).prodMk (continuous_pi fun j=>(continuous_apply (payload j)).comp h.snd)⟩

theorem rawPureTaggedStoneMap_surjective (V : ℕ → Set Ω)
    (hV : ∀ j, RawMS (m ⊔ n) (V j)) (hDj : Pairwise (Disjoint on V))
    {U : Set Ω} (hU : RawMS m U) (hVU : ∀ j, V j ⊆ U)
    (hHull : ∀ j, rawBaseHull (m := m) μ (V j) =ᵐ[μ] U)
    (A : ℕ → RawPureCubeColumn → Bool)
    (hA : ∀ (s : Finset RawPureCubeColumn) (b : s → Bool) (N : ℕ),
      ∃ j ≥ N, ∀ x : s, A j x.1 = b x)
    (tags : T ↪ RawPureCubeColumn) (payload : I ↪ RawPureCubeColumn) (t : T → Bool)
    (hSep : ∀ a b, tags a ≠ payload b) :
    Surjective (rawPureTaggedStoneMap μ U V hV A tags t payload) := by
  intro y
  obtain ⟨f,hTags,hPay⟩ := exists_rawPureExtendTagPayload tags payload hSep t y.2
  obtain ⟨z,hz⟩ := rawPureStoneTailCubeMap_surjective μ V hV hDj hU hVU hHull A hA (y.1,f)
  have hTag : z.1 ∈ rawPureStoneTag V hV A tags t := Set.mem_iInter.mpr fun j=>
    (congrFun (congrArg Prod.snd hz) (tags j)).trans (hTags j)
  refine ⟨⟨z.1,z.2,hTag⟩,?_⟩
  have hb : (rawPureStoneTailCubeMap μ U V hV A z).1 = y.1 := congrArg Prod.fst hz
  exact Prod.ext hb (funext fun j=>(congrFun (congrArg Prod.snd hz) (payload j)).trans (hPay j))

theorem rawPureBaseCarrier_clopen_basis (U : Set Ω) :
    IsTopologicalBasis {C : Set (RawPureBaseCarrier μ U) | IsClopen C} := by
  let C := rawPureClosedCarrier ((rawPureBaseRadon μ U).1 : Measure (RawPureBaseStone m))
  have h := isTopologicalBasis_subtype (rawStoneHat_basis_all_clopens (rawSigmaAlgebra m)) (fun x=>x∈C)
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hD=>hD.isOpen) ?_
  intro x U hx hU
  obtain ⟨_,⟨D,hD,rfl⟩,hx',hSub⟩ := h.exists_subset_of_mem_open hx hU
  exact ⟨_,hD.preimage continuous_subtype_val,hx',hSub⟩

#print axioms rawPureTaggedStoneMap_surjective
#print axioms rawPureBaseCarrier_clopen_basis

noncomputable def rawPureBaseCarrierMeasure (U : Set Ω) : Measure (RawPureBaseCarrier μ U) :=
  ((rawPureBaseRadon μ U).1 : Measure (RawPureBaseStone m)).comap Subtype.val

theorem rawPureBaseCarrierMeasure_spec (U : Set Ω) :
    IsFiniteMeasure (rawPureBaseCarrierMeasure μ U) ∧ (rawPureBaseCarrierMeasure μ U).Regular ∧
    (rawPureBaseCarrierMeasure μ U).map Subtype.val = (rawPureBaseRadon μ U).1.val := by
  let ν := (rawPureBaseRadon μ U).1.val
  let : ν.Regular := (rawPureBaseRadon μ U).2
  let C := rawPureClosedCarrier ν
  have hC : IsClosed C := rawPureClosedCarrier_closed ν
  obtain ⟨hf,hR,hMap⟩ := closedSubtype_comap_regular ν hC
  have hFull : ν.restrict C = ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (rawPureClosedCarrier_conull ν))
  exact ⟨hf,hR,hMap.trans hFull⟩

/-- Extreme lifting under the full compact topology gives the actual
event chart into the ordinary fair product, because the full-Borel
payload is exactly its probability-algebra completion. -/
theorem exists_rawPureTaggedMeasureChart (V : ℕ → Set Ω)
    (hV : ∀ j, RawMS (m ⊔ n) (V j)) (hDj : Pairwise (Disjoint on V))
    {U : Set Ω} (hU : RawMS m U) (hVU : ∀ j, V j ⊆ U)
    (hHull : ∀ j, rawBaseHull (m := m) μ (V j) =ᵐ[μ] U)
    (A : ℕ → RawPureCubeColumn → Bool)
    (hA : ∀ (s : Finset RawPureCubeColumn) (b : s → Bool) (N : ℕ),
      ∃ j ≥ N, ∀ x : s, A j x.1 = b x)
    (tags : T ↪ RawPureCubeColumn) (payload : I ↪ RawPureCubeColumn) (t : T → Bool)
    (hSep : ∀ a b, tags a ≠ payload b) :
    let X := ↥(rawPureTaggedStoneDomain μ U V hV A tags t)
    let Y := RawPureBaseCarrier μ U
    let _ : IsFiniteMeasure (rawPureBaseCarrierMeasure μ U) := (rawPureBaseCarrierMeasure_spec μ U).1
    let β := (rawPureFairProduct (rawPureBaseCarrierMeasure μ U) I).law
    let p := rawPureTaggedStoneMap μ U V hV A tags t payload
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.Regular ∧
      @MeasurePreserving X (Y × (I→Bool)) _ (rawPureProductSigma Y I) p ν β ∧
      ∀ E : Set X, MeasurableSet E →
        ∃ D : Set (Y × (I→Bool)), RawMS (rawPureProductSigma Y I) D ∧ E =ᵐ[ν] p ⁻¹' D := by
  dsimp only
  let X := ↥(rawPureTaggedStoneDomain μ U V hV A tags t)
  let Y := RawPureBaseCarrier μ U
  let p := rawPureTaggedStoneMap μ U V hV A tags t payload
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (rawPureTaggedStoneDomain_closed μ U V hV A tags t).isCompact
  let : CompactSpace Y := isCompact_iff_compactSpace.mp
    (rawPureClosedCarrier_closed ((rawPureBaseRadon μ U).1 : Measure (RawPureBaseStone m))).isCompact
  let : MeasurableSpace (Y × (I→Bool)) := borel _
  let : BorelSpace (Y × (I→Bool)) := ⟨rfl⟩
  let β₀ := rawPureBaseCarrierMeasure μ U
  let : IsFiniteMeasure β₀ := (rawPureBaseCarrierMeasure_spec μ U).1
  let : β₀.Regular := (rawPureBaseCarrierMeasure_spec μ U).2.1
  let β : @Measure (Y × (I→Bool)) (rawPureProductSigma Y I) := (rawPureFairProduct β₀ I).law
  have hSurj : Surjective p := rawPureTaggedStoneMap_surjective μ V hV hDj hU hVU hHull A hA tags payload t hSep
  obtain ⟨η,hη,hηR,hηTrim,hηTrace⟩ :=
    exists_rawPureCompactFairProduct_full (I:=I) (rawPureBaseCarrier_clopen_basis μ U) β₀
  obtain ⟨ν,hν,hνR,hMap,hExt⟩ := compactRadon_extreme_lift p hSurj η
  have mpFull : MeasurePreserving p ν η := ⟨p.continuous.measurable,hMap⟩
  have hIncl : rawPureProductSigma Y I ≤ borel (Y × (I→Bool)) := rawPureProductSigma_le_borel Y I
  have hm : @Measurable X (Y × (I→Bool)) _ (rawPureProductSigma Y I) p := mpFull.measurable.mono le_rfl hIncl
  have mp : @MeasurePreserving X (Y × (I→Bool)) _ (rawPureProductSigma Y I) p ν β := by
    refine @MeasurePreserving.mk X (Y × (I→Bool)) _ (rawPureProductSigma Y I) p ν β hm ?_
    apply @Measure.ext _ (rawPureProductSigma Y I)
    intro D hD
    calc
      (@Measure.map X (Y × (I→Bool)) _ (rawPureProductSigma Y I) p ν) D = ν (p ⁻¹' D) :=
        Measure.map_apply hm hD
      _ = η D := (Measure.map_apply mpFull.measurable (hIncl D hD)).symm.trans
        (congrArg (fun ρ : Measure (Y × (I→Bool))=>ρ D) hMap)
      _ = (η.trim hIncl) D := (trim_measurableSet_eq hIncl hD).symm
      _ = β D := congrArg (fun ρ : @Measure (Y × (I→Bool)) (rawPureProductSigma Y I)=>ρ D) hηTrim
  let F : Set (Measure X) := {σ | σ.map p = η}
  have hE : MidpointExtremeLift F ν := compactRadon_midpointExtreme_all_lifts p η ν hExt
  have hMarg : ∀ ⦃σ : Measure X⦄, σ ∈ F → σ.map p = ν.map p :=
    fun {σ} h => (show σ.map p=η from h).trans hMap.symm
  have hSat : SameMarginalACSaturatedAt p F ν := fun _ _ h=>h.trans hMap
  have trace := (midpointExtremeLift_iff_eventTrace p mpFull.measurable F ν hMarg hSat).mp hE
  refine ⟨ν,hν,hνR,mp,fun E hEset=>?_⟩
  obtain ⟨D,hD,eD⟩ := trace E hEset
  obtain ⟨B,hB,eB⟩ := hηTrace D hD
  have hBmap : ∀ᵐ y ∂ν.map p, (y∈D) = (y∈B) := by rw [hMap]; exact eB
  have hPull : p ⁻¹' D =ᵐ[ν] p ⁻¹' B :=
    ae_of_ae_map (p := fun y=>(y∈D)=(y∈B)) mpFull.aemeasurable hBmap
  exact ⟨B,hB,eD.trans hPull⟩

#print axioms rawPureBaseCarrierMeasure_spec
#print axioms exists_rawPureTaggedMeasureChart

end TaggedTailMap
end
end InvariantsAndUniversality.MeasureGeometry
