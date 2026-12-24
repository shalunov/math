import CompleteEventTraceLpLatticeEquivalence
import PrintedPureBandTaggedChart1173

open Set Function Filter MeasureTheory
open scoped ENNReal

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section MarkedPullback
variable {S H X B : Type*} [MeasurableSpace S] [MeasurableSpace H] [MeasurableSpace X]
variable [MeasurableSpace B] {σ : Measure S} {ν : Measure H} {β : Measure X}
variable [IsFiniteMeasure σ] [IsFiniteMeasure ν] [IsFiniteMeasure β]

omit [IsFiniteMeasure σ] [IsFiniteMeasure ν] in
theorem rawPureL1_comp_restrict_integral (f : S → H) (hp : MeasurePreserving f σ ν)
    (g : Lp ℝ 1 ν) (C : Set H) (hC : MeasurableSet C) :
    (∫ x in f ⁻¹' C, (Lp.compMeasurePreserving f hp g) x ∂σ) = ∫ y in C, g y ∂ν := by
  have hR := hp.restrict_preimage hC
  calc
    _ = ∫ x in f ⁻¹' C, g (f x) ∂σ :=
      integral_congr_ae ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le
        (Lp.coeFn_compMeasurePreserving g hp))
    _ = _ := by
      rw [←hR.map_eq]
      exact (integral_map hR.aemeasurable
        (Lp.stronglyMeasurable g).aestronglyMeasurable).symm

omit [MeasurableSpace S] [IsFiniteMeasure σ] [IsFiniteMeasure ν] [IsFiniteMeasure β] in
/-- Isometric order coordinates and the whole marked signed marginal. -/
structure RawPureMarkedL1 (ν : Measure H) (β : Measure X) (p : H → B) (q : X → B) where
  equiv : Lp ℝ 1 β ≃ₗᵢ[ℝ] Lp ℝ 1 ν
  positive : ∀ g, (0 ≤ equiv g ↔ 0 ≤ g)
  mark : ∀ (g : Lp ℝ 1 β) (E : Set B), MeasurableSet E →
    (∫ x in p ⁻¹' E, (equiv g) x ∂ν) = ∫ y in q ⁻¹' E, g y ∂β

/-- Two complete physical charts with the same original marked
readout identify the signed L¹ spaces, including every base event. -/
theorem rawPureMarkedL1_of_two_charts
    (i : S → H) (f : S → X) (hi : MeasurePreserving i σ ν) (hf : MeasurePreserving f σ β)
    (hI : ∀ E : Set S, MeasurableSet E →
      ∃ D : Set H, MeasurableSet D ∧ ∀ᵐ x∂σ,(i x∈D)↔x∈E)
    (hF : ∀ E : Set S, MeasurableSet E →
      ∃ D : Set X, MeasurableSet D ∧ ∀ᵐ x∂σ,(f x∈D)↔x∈E)
    (p : H → B) (q : X → B) (hp : Measurable p) (hq : Measurable q)
    (hComm : ∀ x, p (i x) = q (f x)) :
    Nonempty (RawPureMarkedL1 ν β p q) := by
  let eᵢ := l1PullbackEquivOfCompleteEventTrace (𝕜:=ℝ) i hi hI
  let eF := l1PullbackEquivOfCompleteEventTrace (𝕜:=ℝ) f hf hF
  let e := eF.trans eᵢ.symm
  refine ⟨⟨e,?_,?_⟩⟩
  · intro g
    have H₀ := l1PullbackEquivOfCompleteEventTrace_positive_iff i hi hI (e g)
    have H₁ := l1PullbackEquivOfCompleteEventTrace_positive_iff f hf hF g
    change 0 ≤ eᵢ (e g) ↔ 0 ≤ e g at H₀
    change 0 ≤ eF g ↔ 0 ≤ g at H₁
    have he : eᵢ (e g) = eF g := eᵢ.apply_symm_apply _
    rw [he] at H₀
    exact H₀.symm.trans H₁
  · intro g E hE
    have H₀ := rawPureL1_comp_restrict_integral i hi (e g) (p ⁻¹' E) (hp hE)
    have H₁ := rawPureL1_comp_restrict_integral f hf g (q ⁻¹' E) (hq hE)
    have he : eᵢ (e g) = eF g := eᵢ.apply_symm_apply _
    change (∫ x in i ⁻¹' (p ⁻¹' E), (eᵢ (e g)) x ∂σ) = _ at H₀
    change (∫ x in f ⁻¹' (q ⁻¹' E), (eF g) x ∂σ) = _ at H₁
    have hSet : i ⁻¹' (p ⁻¹' E) = f ⁻¹' (q ⁻¹' E) := by
      ext x
      change p (i x) ∈ E ↔ q (f x) ∈ E
      rw [hComm]
    rw [he,hSet] at H₀
    exact H₀.symm.trans H₁

#print axioms rawPureL1_comp_restrict_integral
#print axioms rawPureMarkedL1_of_two_charts

end MarkedPullback

section AmbientPureRow
variable {Ω I T : Type*} {m n : MeasurableSpace Ω}
variable (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]

local instance rawPureAmbientBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) := borel _
local instance rawPureAmbientBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

/-- Actual regular law in the original join Stone space, with pure raw
charge, tag and tail carriers, and a signed Banach-lattice coordinate
preserving all original base readings. -/
theorem exists_rawPureAmbientMarkedRow (V : ℕ → Set Ω)
    (hV : ∀ j, RawMS (m ⊔ n) (V j)) (hDj : Pairwise (Disjoint on V))
    {U : Set Ω} (hU : RawMS m U) (hVU : ∀ j, V j ⊆ U)
    (hHull : ∀ j, rawBaseHull (m := m) μ (V j) =ᵐ[μ] U)
    (A : ℕ → RawPureCubeColumn → Bool)
    (hA : ∀ (s : Finset RawPureCubeColumn) (b : s → Bool) (N : ℕ),
      ∃ j ≥ N, ∀ x : s, A j x.1 = b x)
    (tags : T ↪ RawPureCubeColumn) (payload : I ↪ RawPureCubeColumn) (t : T → Bool)
    (hSep : ∀ a b, tags a ≠ payload b) :
    let _ : IsFiniteMeasure (rawPureBaseCarrierMeasure μ U) := (rawPureBaseCarrierMeasure_spec μ U).1
    let β := (rawPureFairProduct (rawPureBaseCarrierMeasure μ U) I).law
    ∃ ν : CompactRadonFiniteMeasure (RawPureJoinStone m n),
      (ν.1 : Measure (RawPureJoinStone m n)).map (rawPureStoneBaseMap m n) = (rawPureBaseRadon μ U).1.val ∧
      (ν.1 : Measure (RawPureJoinStone m n)) (rawPureStoneTail V hV)ᶜ = 0 ∧
      (ν.1 : Measure (RawPureJoinStone m n)) (rawPureStoneTag V hV A tags t)ᶜ = 0 ∧
      RawPurePositive (radonRawCharge ν) ∧
      Nonempty (RawPureMarkedL1 (ν.1 : Measure (RawPureJoinStone m n)) β
        (rawPureStoneBaseMap m n) (fun y : RawPureBaseCarrier μ U × (I→Bool)=>y.1.1)) := by
  dsimp only
  let X := ↥(rawPureTaggedStoneDomain μ U V hV A tags t)
  let Y := RawPureBaseCarrier μ U
  let H := RawPureJoinStone m n
  let B := RawPureBaseStone m
  let f := rawPureTaggedStoneMap μ U V hV A tags t payload
  let β₀ := rawPureBaseCarrierMeasure μ U
  let : IsFiniteMeasure β₀ := (rawPureBaseCarrierMeasure_spec μ U).1
  let β := (rawPureFairProduct β₀ I).law
  let : IsFiniteMeasure β := (rawPureFairProduct β₀ I).finite
  obtain ⟨ρ,hρ,hρR,hF,hFTrace⟩ := exists_rawPureTaggedMeasureChart μ V hV hDj hU hVU hHull A hA tags payload t hSep
  let i : X → H := Subtype.val
  let p : H → B := rawPureStoneBaseMap m n
  let q : Y × (I→Bool) → B := fun y=>y.1.1
  have iC : Continuous i := continuous_subtype_val
  have im : MeasurableEmbedding i :=
    MeasurableEmbedding.subtype_coe (rawPureTaggedStoneDomain_closed μ U V hV A tags t).measurableSet
  have pm : Measurable p := (rawPureStoneBaseMap m n).continuous.measurable
  have qm : Measurable q := measurable_subtype_coe.comp measurable_fst
  let τ := ρ.map i
  let : τ.InnerRegular := Measure.InnerRegular.map_of_continuous iC
  have hτ : τ.Regular := regular_of_finite_innerRegular τ
  let ν : CompactRadonFiniteMeasure H := ⟨⟨τ,inferInstance⟩,hτ⟩
  have hI : MeasurePreserving i ρ τ := ⟨im.measurable,rfl⟩
  have hITrace (E : Set X) (hE : MeasurableSet E) :
      ∃ D : Set H, MeasurableSet D ∧ ∀ᵐ x∂ρ,(i x∈D)↔x∈E := by
    refine ⟨i '' E,im.measurableSet_image' hE,Filter.Eventually.of_forall fun x=>?_⟩
    constructor
    · rintro ⟨y,hy,hyx⟩
      exact im.injective hyx ▸ hy
    · exact fun hx=>⟨x,hx,rfl⟩
  have hFullTrace (E : Set X) (hE : MeasurableSet E) :
      ∃ D : Set (Y × (I→Bool)), MeasurableSet D ∧ ∀ᵐ x∂ρ,(f x∈D)↔x∈E := by
    obtain ⟨D,hm,he⟩ := hFTrace E hE
    exact ⟨D,hm,he.mono (fun _ h=>Iff.of_eq h.symm)⟩
  have hComm : ∀ x : X, p (i x) = q (f x) := fun _=>rfl
  have hFirst : β.map Prod.fst = β₀ := by
    change (β₀.prod (rawPureFairCoinLaw I)).map Prod.fst = β₀
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hMarg : τ.map p = (rawPureBaseRadon μ U).1.val := by
    calc
      τ.map p = ρ.map (p ∘ i) := Measure.map_map pm im.measurable
      _ = ρ.map (q ∘ f) := congrArg (fun g : X→B=>ρ.map g) (funext hComm)
      _ = β.map q := (Measure.map_map qm hF.measurable).symm.trans
        (congrArg (fun d : Measure (Y × (I→Bool))=>d.map q) hF.map_eq)
      _ = (β.map Prod.fst).map (Subtype.val : Y → B) := (Measure.map_map measurable_subtype_coe measurable_fst).symm
      _ = (rawPureBaseRadon μ U).1.val := (congrArg (fun d : Measure Y=>d.map (Subtype.val : Y → B)) hFirst).trans
        (rawPureBaseCarrierMeasure_spec μ U).2.2
  have carry (C : Set H) (hC : MeasurableSet C) (h : ∀ x : X, i x ∈ C) : τ Cᶜ = 0 := by
    rw [show τ Cᶜ = (ρ.map i) Cᶜ from rfl,Measure.map_apply im.measurable hC.compl]
    have he : i ⁻¹' Cᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x h₀=>h₀ (h x)
    rw [he,measure_empty]
  have hT : τ (rawPureStoneTail V hV)ᶜ = 0 :=
    carry _ (rawPureStoneTail_closed V hV).measurableSet (fun x=>x.2.1.1)
  have hTag : τ (rawPureStoneTag V hV A tags t)ᶜ = 0 :=
    carry _ (rawPureStoneTag_closed V hV A tags t).measurableSet (fun x=>x.2.2)
  have hL : Nonempty (RawPureMarkedL1 τ β p q) :=
    rawPureMarkedL1_of_two_charts (β:=β) i f hI hF hITrace hFullTrace p q pm qm hComm
  exact ⟨ν,hMarg,hT,hTag,rawPurePositive_of_stoneTail_carried V hV hDj ν hT,hL⟩

#print axioms exists_rawPureAmbientMarkedRow
end AmbientPureRow

end
end InvariantsAndUniversality.MeasureGeometry
