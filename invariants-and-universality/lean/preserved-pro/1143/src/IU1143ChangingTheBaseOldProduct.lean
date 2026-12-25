module

public import IU1143ChangingTheBasePrincipalChart
public import Mathlib.MeasureTheory.Measure.Trim

@[expose] public section

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
noncomputable section

section Old
variable {B : Type*} [MeasurableSpace B]
local instance rawCoarse : MeasurableSpace (OriginalRawStone B) := clopenSigma _

theorem oldPoint_coarse_measurable1143 (B : Type*) [MeasurableSpace B] :
    Measurable (rawStonePoint (measurableConcreteSetAlgebra B)) := by
  apply measurable_generateFrom
  intro C hC
  obtain ⟨U, rfl⟩ := rawStoneHat_surj_clopen _ hC
  rw [rawStoneHat_preimage]
  exact U.2

variable {Z : Type*} [MeasurableSpace Z]

theorem oldProduct_projection_separates1143
    (r : Measure (B × Z)) (u v : ActualPrincipalCone r)
    (he : u.1.map (Prod.map (rawStonePoint (measurableConcreteSetAlgebra B)) (id : Z → Z)) =
      v.1.map (Prod.map (rawStonePoint (measurableConcreteSetAlgebra B)) (id : Z → Z))) :
    u.1 = v.1 := by
  let T := measurableConcreteSetAlgebra B
  let p := Prod.map (rawStonePoint T) (id : Z → Z)
  have hp : Measurable p := (oldPoint_coarse_measurable1143 B).prodMap measurable_id
  apply Measure.ext_prod
  intro A D hA hD
  let V := rawStoneHat T ⟨A,hA⟩
  have hV := clopenSigma_basic (rawStoneHat_isClopen T ⟨A,hA⟩)
  have e : p ⁻¹' (V ×ˢ D) = A ×ˢ D := by
    change (rawStonePoint T ⁻¹' rawStoneHat T ⟨A,hA⟩) ×ˢ D = A ×ˢ D
    rw [rawStoneHat_preimage]
  rw [← e, ← Measure.map_apply hp (hV.prod hD), ← Measure.map_apply hp (hV.prod hD)]
  exact congrArg (fun μ : Measure (OriginalRawStone B × Z) => μ (V ×ˢ D)) he

end Old

section Product
variable {S T Z : Type*}
variable [TopologicalSpace S] [CompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
variable [TopologicalSpace T]
variable [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
omit [CompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S] [CompactSpace Z] [T2Space Z] in
theorem physicalProjection_measurable1143 {g : S → T} (hg : Continuous g) :
    @Measurable (S × Z) (T × Z) (borel _) ((clopenSigma T).prod (clopenSigma Z))
      (Prod.map g (id : Z → Z)) := by
  let _ : MeasurableSpace (S × Z) := borel _
  let _ : BorelSpace (S × Z) := ⟨rfl⟩
  let _ : MeasurableSpace T := clopenSigma T
  let _ : MeasurableSpace Z := clopenSigma Z
  have h₁ : Measurable (fun w : S × Z => g w.1) := by
    apply measurable_generateFrom
    exact fun _ h => ((show IsClopen _ from h).isOpen.preimage (hg.comp continuous_fst)).measurableSet
  have h₂ : Measurable (Prod.snd : S × Z → Z) := by
    apply measurable_generateFrom
    exact fun _ h => ((show IsClopen _ from h).isOpen.preimage continuous_snd).measurableSet
  exact h₁.prodMk h₂

omit [MeasurableSpace S] [BorelSpace S] in
theorem physicalProduct_projection_separates1143
    (hS : IsTopologicalBasis {C : Set S | IsClopen C})
    (hZ : IsTopologicalBasis {C : Set Z | IsClopen C})
    {g : S → T} (hg : Continuous g)
    (hfull : ∀ U : Set S, IsClopen U → ∃ V : Set T, IsClopen V ∧ g ⁻¹' V = U)
    (s : @Measure (S × Z) (borel _)) [@IsFiniteMeasure _ (borel _) s]
    [@Measure.Regular _ (borel _) _ s] :
    letI : MeasurableSpace (S × Z) := borel _
    letI : MeasurableSpace T := clopenSigma T
    letI : MeasurableSpace Z := clopenSigma Z
    ∀ u v : ActualPrincipalCone s,
      u.1.map (Prod.map g (id : Z → Z)) = v.1.map (Prod.map g (id : Z → Z)) →
      u.1 = v.1 := by
  let _ : MeasurableSpace (S × Z) := borel _
  let _ : MeasurableSpace T := clopenSigma T
  let _ : MeasurableSpace Z := clopenSigma Z
  intro u v he
  let _ : BorelSpace (S × Z) := ⟨rfl⟩
  refine clopenBasis_projection_separates1143 s
    (physicalProjection_measurable1143 hg) (hS.prod hZ) ?_ ?_ u v he
  · rintro _ ⟨U,hU,D,hD,rfl⟩
    exact (show IsClopen U from hU).prod hD
  · rintro _ ⟨U,hU,D,hD,rfl⟩
    obtain ⟨V,hV,e⟩ := hfull U hU
    refine ⟨V ×ˢ D, (clopenSigma_basic hV).prod (clopenSigma_basic hD), ?_⟩
    change (g ⁻¹' V) ×ˢ D = U ×ˢ D
    rw [e]

theorem physicalProduct_projection_law1143
    {g : S → T} (hg : Continuous g)
    (b : Measure S) [IsFiniteMeasure b] [b.Regular]
    (e : @Measure Z (clopenSigma Z)) [@IsFiniteMeasure _ (clopenSigma Z) e]
    (η : @Measure Z (borel Z)) [@IsProbabilityMeasure Z (borel Z) η]
    [@Measure.Regular Z (borel Z) _ η]
    (hη : η.trim clopenSigma_le_borel = e) :
    letI : MeasurableSpace T := clopenSigma T
    letI : MeasurableSpace Z := borel Z
    letI : BorelSpace Z := ⟨rfl⟩
    @Measure.prod T Z (clopenSigma T) (clopenSigma Z) (b.map g) e =
      @Measure.map (S × Z) (T × Z) (borel _) ((clopenSigma T).prod (clopenSigma Z))
        (Prod.map g (id : Z → Z)) (coinProduct b η) := by
  let _ : MeasurableSpace T := clopenSigma T
  let _ : MeasurableSpace Z := clopenSigma Z
  let _ : MeasurableSpace (S × Z) := borel _
  let q := Prod.map g (id : Z → Z)
  have hq : Measurable q := physicalProjection_measurable1143 hg
  have hg' : Measurable g :=
    measurable_generateFrom fun _ h => ((show IsClopen _ from h).isOpen.preimage hg).measurableSet
  apply Measure.prod_eq_generateFrom (C := {U : Set T | IsClopen U})
    (D := {V : Set Z | IsClopen V}) rfl rfl (clopenPi1143 T) (clopenPi1143 Z)
    (clopenSpanning1143 _) (clopenSpanning1143 _)
  intro V hV D hD
  have hV' := clopenSigma_basic (show IsClopen V from hV)
  have hD' := clopenSigma_basic (show IsClopen D from hD)
  rw [Measure.map_apply hq (hV'.prod hD'), Measure.map_apply hg' hV',
    ← hη, trim_measurableSet_eq _ hD']
  let _ : MeasurableSpace Z := borel _
  let _ : BorelSpace Z := ⟨rfl⟩
  exact coinProduct_rectangle b η (g ⁻¹' V) (hg' hV') D
    (show IsClopen D from hD).isClosed.isCompact

end Product

#print axioms oldProduct_projection_separates1143
#print axioms physicalProduct_projection_separates1143
#print axioms physicalProduct_projection_law1143
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
