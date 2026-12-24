module
public import OriginalFibreMaharamRecovered
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.LpOrder
public section
open MeasureTheory Set Function
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry
open RelativeDivisibility RelativeFairOrdinals
noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 450000

section CompleteReadoutL1
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {𝕜 : Type*} [RCLike 𝕜]

/-- A full modulo-null event trace makes the genuine pullback on Bochner
L¹ onto, without choosing representatives uniformly across all events. -/
theorem l1_pullback_surjective_of_complete_eventTrace (f : X→Y)
    (H : MeasurePreserving f μ ν)
    (hComplete : ∀ A : Set X,MeasurableSet A→
      ∃ B : Set Y,MeasurableSet B ∧ ∀ᵐ x∂μ,(f x∈B) ↔ x∈A) :
    Surjective (Lp.compMeasurePreservingₗᵢ (E:=𝕜) (p:=1) 𝕜 f H) := by
  let U := Lp.compMeasurePreservingₗᵢ (E:=𝕜) (p:=1) 𝕜 f H
  change ∀ q, q∈range U
  apply Lp.induction (by simp) (fun q=>q∈range U)
  · intro c A mA hA
    obtain ⟨B,mB,hAB⟩ := hComplete A mA
    refine ⟨indicatorConstLp 1 mB (measure_ne_top ν _) c,?_⟩
    change Lp.compMeasurePreserving f H _=_
    rw [Lp.indicatorConstLp_compMeasurePreserving mB _ c H,
      Lp.simpleFunc.coe_indicatorConst]
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (p:=1) (s:=f⁻¹' B) (c:=c)
        (hs:=mB.preimage H.measurable) (hμs:=measure_ne_top μ _),
      indicatorConstLp_coeFn (p:=1) (s:=A) (c:=c) (hs:=mA) (hμs:=hA.ne),hAB] with x h₁ h₂ he
    rw [h₁,h₂]
    by_cases hh : x∈A
    · rw [indicator_of_mem (show x∈f⁻¹' B from he.mpr hh),indicator_of_mem hh]
    · rw [indicator_of_notMem (show x∉f⁻¹' B from fun hd=>hh (he.mp hd)),indicator_of_notMem hh]
  · rintro a b _ _ _ ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,(map_add U u v).trans (congrArg₂ (·+·) hu hv)⟩
  · exact U.isometry.isClosedEmbedding.isClosed_range

noncomputable def l1PullbackEquivOfCompleteEventTrace (f : X→Y)
    (H : MeasurePreserving f μ ν)
    (hComplete : ∀ A : Set X,MeasurableSet A→
      ∃ B : Set Y,MeasurableSet B ∧ ∀ᵐ x∂μ,(f x∈B) ↔ x∈A) :
    Lp 𝕜 1 ν ≃ₗᵢ[𝕜] Lp 𝕜 1 μ :=
  LinearIsometryEquiv.ofSurjective _
    (l1_pullback_surjective_of_complete_eventTrace f H hComplete)

theorem l1PullbackEquivOfCompleteEventTrace_positive_iff
    (f : X→Y) (H : MeasurePreserving f μ ν)
    (hComplete : ∀ A : Set X,MeasurableSet A→
      ∃ B : Set Y,MeasurableSet B ∧ ∀ᵐ x∂μ,(f x∈B) ↔ x∈A)
    (g : Lp ℝ 1 ν) :
    0≤l1PullbackEquivOfCompleteEventTrace f H hComplete g ↔ 0≤g := by
  change 0≤Lp.compMeasurePreserving f H g ↔ 0≤g
  rw [← Lp.coeFn_le,← Lp.coeFn_le]
  have zμ := Lp.coeFn_zero (E:=ℝ) (p:=1) (μ:=μ)
  have zν := Lp.coeFn_zero (E:=ℝ) (p:=1) (μ:=ν)
  have hf := Lp.coeFn_compMeasurePreserving g H
  let P : Y→Prop := fun y=>0≤g y
  have e := ae_map_iff (p:=P) H.aemeasurable
    (show MeasurableSet {y | P y} from (Lp.stronglyMeasurable g).measurable measurableSet_Ici)
  rw [H.map_eq] at e
  constructor
  · intro h
    have hh : ∀ᵐ x∂μ,P (f x) := by
      filter_upwards [h,zμ,hf] with x hx h0 hcomp
      change (0 : Lp ℝ 1 μ) x ≤ Lp.compMeasurePreserving f H g x at hx
      change (0 : Lp ℝ 1 μ) x = 0 at h0
      change Lp.compMeasurePreserving f H g x = g (f x) at hcomp
      rwa [h0,hcomp] at hx
    filter_upwards [e.mpr hh,zν] with y hy h0
    change (0 : Lp ℝ 1 ν) y = 0 at h0
    change (0 : Lp ℝ 1 ν) y ≤ g y
    rwa [h0]
  · intro h
    have hg : ∀ᵐ y∂ν,P y := by
      filter_upwards [h,zν] with y hy h0
      change (0 : Lp ℝ 1 ν) y ≤ g y at hy
      change (0 : Lp ℝ 1 ν) y = 0 at h0
      rwa [h0] at hy
    filter_upwards [e.mp hg,zμ,hf] with x hx h0 hcomp
    change (0 : Lp ℝ 1 μ) x = 0 at h0
    change Lp.compMeasurePreserving f H g x = g (f x) at hcomp
    change (0 : Lp ℝ 1 μ) x ≤ Lp.compMeasurePreserving f H g x
    rwa [h0,hcomp]

#print axioms l1_pullback_surjective_of_complete_eventTrace
#print axioms l1PullbackEquivOfCompleteEventTrace_positive_iff
end CompleteReadoutL1

section AbsoluteFairL1BuildingBlocks
universe u
variable {X Y : Type u} [mx : MeasurableSpace X] [my : MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (κ : Cardinal.{u})

theorem bottomHomogeneousChart_physical_readout
    (h : HomogeneousFibreChart (large:=mx) μ ⊥ bot_le (RelativeFibreShape.ofCardinal κ)) :
    MeasurePreserving h.read μ h.law ∧
      ∀ A : Set X, MeasurableSet A→∃ B : Set (RelativeFibreShape.ofCardinal κ).Fibre,
        MeasurableSet B ∧ ∀ᵐ x∂μ, (h.read x∈B) ↔ x∈A := by
  letI := h.probability
  let v := viewMap X (⊥ : MeasurableSpace X)
  have mv : Measurable v := viewMap_measurable bot_le
  have ml : MeasurePreserving h.read μ h.law := by
    refine ⟨h.measurable,?_⟩
    have hz := congrArg (Measure.map Prod.snd) h.product
    rw [Measure.map_map measurable_snd (mv.prodMk h.measurable), Measure.map_snd_prod] at hz
    rw [show observable (large:=mx) μ (bot_le : (⊥ : MeasurableSpace X) ≤ mx) univ univ = 1 by
      rw [observable, Measure.restrict_univ, Measure.map_apply mv MeasurableSet.univ, preimage_univ, measure_univ],
      one_smul] at hz
    exact hz
  refine ⟨ml,?_⟩
  intro A mA
  obtain ⟨U,mU,hU⟩ := h.complete A mA
  let F : Type u := (RelativeFibreShape.ofCardinal κ).Fibre
  have hCases :
      MeasurableSet[(inferInstance : MeasurableSpace F).comap h.read]
        ((fun x=>(v x,h.read x))⁻¹' U) := by
    have hm : MeasurableSet[
        (inferInstance : MeasurableSpace (View X (⊥ : MeasurableSpace X) × F)).comap
            (fun x=>(v x,h.read x))] ((fun x=>(v x,h.read x))⁻¹' U) :=
      ⟨U,mU,rfl⟩
    rw [show (inferInstance : MeasurableSpace (View X (⊥ : MeasurableSpace X) × F)) =
      (inferInstance : MeasurableSpace (View X (⊥ : MeasurableSpace X))).prod
        (inferInstance : MeasurableSpace F) from rfl, MeasurableSpace.comap_prodMk] at hm
    have hv : (inferInstance : MeasurableSpace (View X (⊥ : MeasurableSpace X))).comap v = ⊥ := by
      change ((⊥ : MeasurableSpace X).comap View.point).comap v=⊥
      rw [MeasurableSpace.comap_bot,MeasurableSpace.comap_bot]
    rwa [hv,bot_sup_eq] at hm
  obtain ⟨B,mB,hB⟩ := hCases
  refine ⟨B,mB,?_⟩
  filter_upwards [hU] with x hx
  have e := Set.ext_iff.mp hB x
  exact e.trans hx

theorem same_bottom_relative_type_actual_l1_isometric
    {𝕜 : Type*} [RCLike 𝕜]
    (hμ : RelativelyHomogeneous (large:=mx) μ ⊥ univ κ)
    (hν : RelativelyHomogeneous (large:=my) ν ⊥ univ κ) :
    Nonempty (Lp 𝕜 1 μ ≃ₗᵢ[𝕜] Lp 𝕜 1 ν) := by
  obtain ⟨c⟩ := canonical_homogeneous_fibre_chart_recovered μ ⊥ bot_le κ hμ
  obtain ⟨d⟩ := canonical_homogeneous_fibre_chart_recovered ν ⊥ bot_le κ hν
  letI := c.probability
  letI := d.probability
  have heq := (RelativeFibreShape.ofCardinal κ).fair_unique_recovered c.law d.law c.fair d.fair
  obtain ⟨hc,hc'⟩ := bottomHomogeneousChart_physical_readout μ κ c
  obtain ⟨hd,hd'⟩ := bottomHomogeneousChart_physical_readout ν κ d
  let hc₁ : MeasurePreserving c.read μ d.law := heq ▸ hc
  let h₁ : Lp 𝕜 1 d.law ≃ₗᵢ[𝕜] Lp 𝕜 1 μ := l1PullbackEquivOfCompleteEventTrace c.read hc₁ hc'
  let h₂ : Lp 𝕜 1 d.law ≃ₗᵢ[𝕜] Lp 𝕜 1 ν := l1PullbackEquivOfCompleteEventTrace d.read hd hd'
  exact ⟨h₁.symm.trans h₂⟩

#print axioms bottomHomogeneousChart_physical_readout
#print axioms same_bottom_relative_type_actual_l1_isometric

theorem same_bottom_relative_type_actual_real_l1_lattice_isometric
    (hμ : RelativelyHomogeneous (large:=mx) μ ⊥ univ κ)
    (hν : RelativelyHomogeneous (large:=my) ν ⊥ univ κ) :
    ∃ e : Lp ℝ 1 μ ≃ₗᵢ[ℝ] Lp ℝ 1 ν, ∀ g, 0≤e g ↔ 0≤g := by
  obtain ⟨c⟩ := canonical_homogeneous_fibre_chart_recovered μ ⊥ bot_le κ hμ
  obtain ⟨d⟩ := canonical_homogeneous_fibre_chart_recovered ν ⊥ bot_le κ hν
  letI := c.probability
  letI := d.probability
  have heq := (RelativeFibreShape.ofCardinal κ).fair_unique_recovered c.law d.law c.fair d.fair
  obtain ⟨hc,hc'⟩ := bottomHomogeneousChart_physical_readout μ κ c
  obtain ⟨hd,hd'⟩ := bottomHomogeneousChart_physical_readout ν κ d
  let hc₁ : MeasurePreserving c.read μ d.law := heq ▸ hc
  let h₁ : Lp ℝ 1 d.law ≃ₗᵢ[ℝ] Lp ℝ 1 μ := l1PullbackEquivOfCompleteEventTrace c.read hc₁ hc'
  let h₂ : Lp ℝ 1 d.law ≃ₗᵢ[ℝ] Lp ℝ 1 ν := l1PullbackEquivOfCompleteEventTrace d.read hd hd'
  refine ⟨h₁.symm.trans h₂,fun g=>?_⟩
  change 0≤h₂ (h₁.symm g) ↔ 0≤g
  rw [l1PullbackEquivOfCompleteEventTrace_positive_iff]
  have hh := l1PullbackEquivOfCompleteEventTrace_positive_iff c.read hc₁ hc' (h₁.symm g)
  change 0≤h₁ (h₁.symm g) ↔ 0≤h₁.symm g at hh
  rw [LinearIsometryEquiv.apply_symm_apply] at hh
  exact hh.symm

#print axioms same_bottom_relative_type_actual_real_l1_lattice_isometric
end AbsoluteFairL1BuildingBlocks
end
end InvariantsAndUniversality.MeasureGeometry
