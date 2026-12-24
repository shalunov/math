module

public import IUIntermediateAttainment1061Stock
public import AnalyticHull
import all IUObservableCuts1052Stock
import all IUObservableAnalyticOrderStock
import Mathlib.Tactic.Linarith


@[expose] public section
open Set Function Filter Topology TopologicalSpace MeasureTheory
open InvariantsUniversality.HKLColoring
open InvariantsUniversality.InvariantChoice.ObservableOrder
open scoped Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.CompleteComponents
set_option maxHeartbeats 6500000

def ThreeEdgeCompletion {X Y : Type*} (R : Set (X×Y)) : Prop :=
  ∀ x x' y y',(x,y)∈R→(x',y)∈R→(x',y')∈R→(x,y')∈R

def EdgeComponent {X Y : Type*} (R : Set (X×Y)) : (X⊕Y)→(X⊕Y)→Prop
  | .inl x,.inl u => x=u ∨ ∃ y,(x,y)∈R ∧ (u,y)∈R
  | .inl x,.inr y => (x,y)∈R
  | .inr y,.inl x => (x,y)∈R
  | .inr y,.inr v => y=v ∨ ∃ x,(x,y)∈R ∧ (x,v)∈R

theorem edgeComponent_equivalence {X Y : Type*} (R : Set (X×Y)) (h : ThreeEdgeCompletion R) :
    Equivalence (EdgeComponent R) := by
  constructor
  · intro p; cases p <;> exact Or.inl rfl
  · rintro (x|y) (u|v) H
    · rcases H with e|⟨s,a,b⟩
      · exact Or.inl e.symm
      · exact Or.inr ⟨s,b,a⟩
    · exact H
    · exact H
    · rcases H with e|⟨s,a,b⟩
      · exact Or.inl e.symm
      · exact Or.inr ⟨s,b,a⟩
  · rintro (x|y) (u|v) (w|z) H J
    · rcases H with e|⟨s,a,b⟩
      · exact e.symm ▸ J
      · rcases J with e|⟨t,c,d⟩
        · exact Or.inr ⟨s,a,e ▸ b⟩
        · exact Or.inr ⟨t,h x u s t a b c,d⟩
    · rcases H with e|⟨s,a,b⟩
      · exact e.symm ▸ J
      · exact h x u s z a b J
    · exact Or.inr ⟨v,H,J⟩
    · rcases J with e|⟨s,a,b⟩
      · exact e ▸ H
      · exact h x s v z H a b
    · rcases J with e|⟨s,a,b⟩
      · exact e ▸ H
      · exact h w u s y b a H
    · exact Or.inr ⟨u,H,J⟩
    · rcases H with e|⟨s,a,b⟩
      · exact e.symm ▸ J
      · exact h w s v y J b a
    · rcases H with e|⟨s,a,b⟩
      · exact e.symm ▸ J
      · rcases J with e|⟨t,c,d⟩
        · exact Or.inr ⟨s,a,e ▸ b⟩
        · exact Or.inr ⟨t,h t s v y c b a,d⟩

theorem analytic_union_pair {T : Type*} [TopologicalSpace T]
    {A B : Set T} (hA : AnalyticSet A) (hB : AnalyticSet B) : AnalyticSet (A∪B) := by
  let C (b : Bool) := if b then B else A
  have hC (b : Bool) : AnalyticSet (C b) := by cases b; exact hA; exact hB
  convert AnalyticSet.iUnion hC using 1
  ext x
  rw [mem_iUnion]
  exact ⟨fun h=>h.elim (fun h=>⟨false,h⟩) (fun h=>⟨true,h⟩),fun ⟨b,h⟩=>by
    cases b; exact Or.inl h; exact Or.inr h⟩

theorem edgeComponent_analytic {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [PolishSpace Y] (R : Set (X×Y)) (hR : AnalyticSet R) :
    AnalyticSet {p : (X⊕Y)×(X⊕Y) | EdgeComponent R p.1 p.2} := by
  let L : Set (X×X) := {p | p.1=p.2 ∨ ∃ y,(p.1,y)∈R∧(p.2,y)∈R}
  let U : Set (Y×Y) := {p | p.1=p.2 ∨ ∃ x,(x,p.1)∈R∧(x,p.2)∈R}
  have hL : AnalyticSet L := by
    have hh₁ := hR.preimage
      (((continuous_fst : Continuous (Prod.fst : X×X→X)).comp (continuous_fst : Continuous (Prod.fst : (X×X)×Y→X×X))).prodMk continuous_snd)
    have hh₂ := hR.preimage
      (((continuous_snd : Continuous (Prod.snd : X×X→X)).comp (continuous_fst : Continuous (Prod.fst : (X×X)×Y→X×X))).prodMk continuous_snd)
    have hp := (analytic_inter hh₁ hh₂).image_of_continuous (continuous_fst : Continuous (Prod.fst : (X×X)×Y→X×X))
    have H := analytic_union_pair (isClosed_eq continuous_fst continuous_snd).analyticSet hp
    convert H using 1
    ext p
    constructor
    · rintro (he|⟨z,ha,hb⟩)
      · exact Or.inl he
      · exact Or.inr ⟨(p,z),⟨ha,hb⟩,rfl⟩
    · rintro (he|⟨⟨q,z⟩,⟨ha,hb⟩,rfl⟩)
      · exact Or.inl he
      · exact Or.inr ⟨z,ha,hb⟩
  have hU : AnalyticSet U := by
    have hh₁ := hR.preimage
      ((continuous_snd : Continuous (Prod.snd : (Y×Y)×X→X)).prodMk (continuous_fst.comp continuous_fst))
    have hh₂ := hR.preimage
      ((continuous_snd : Continuous (Prod.snd : (Y×Y)×X→X)).prodMk (continuous_snd.comp continuous_fst))
    have hp := (analytic_inter hh₁ hh₂).image_of_continuous (continuous_fst : Continuous (Prod.fst : (Y×Y)×X→Y×Y))
    have H := analytic_union_pair (isClosed_eq continuous_fst continuous_snd).analyticSet hp
    convert H using 1
    ext p
    constructor
    · rintro (he|⟨z,ha,hb⟩)
      · exact Or.inl he
      · exact Or.inr ⟨(p,z),⟨ha,hb⟩,rfl⟩
    · rintro (he|⟨⟨q,z⟩,⟨ha,hb⟩,rfl⟩)
      · exact Or.inl he
      · exact Or.inr ⟨z,ha,hb⟩
  let fLL (p : X×X) : (X⊕Y)×(X⊕Y) := (Sum.inl p.1,Sum.inl p.2)
  let fLR (p : X×Y) : (X⊕Y)×(X⊕Y) := (Sum.inl p.1,Sum.inr p.2)
  let fRL (p : X×Y) : (X⊕Y)×(X⊕Y) := (Sum.inr p.2,Sum.inl p.1)
  let fRR (p : Y×Y) : (X⊕Y)×(X⊕Y) := (Sum.inr p.1,Sum.inr p.2)
  have hLL : Continuous fLL := (continuous_inl.comp continuous_fst).prodMk (continuous_inl.comp continuous_snd)
  have hLR : Continuous fLR := (continuous_inl.comp continuous_fst).prodMk (continuous_inr.comp continuous_snd)
  have hRL : Continuous fRL := (continuous_inr.comp continuous_snd).prodMk (continuous_inl.comp continuous_fst)
  have hRR : Continuous fRR := (continuous_inr.comp continuous_fst).prodMk (continuous_inr.comp continuous_snd)
  have e : {p : (X⊕Y)×(X⊕Y) | EdgeComponent R p.1 p.2} =
      (fLL '' L ∪ fLR '' R) ∪ (fRL '' R ∪ fRR '' U) := by
    ext p
    constructor
    · rintro h
      rcases p with ⟨x|y,u|v⟩
      · exact Or.inl (Or.inl ⟨(x,u),h,rfl⟩)
      · exact Or.inl (Or.inr ⟨(x,v),h,rfl⟩)
      · exact Or.inr (Or.inl ⟨(u,y),h,rfl⟩)
      · exact Or.inr (Or.inr ⟨(y,v),h,rfl⟩)
    · rintro ((⟨u,h,rfl⟩|⟨u,h,rfl⟩)|(⟨u,h,rfl⟩|⟨u,h,rfl⟩)) <;> exact h
  rw [e]
  exact analytic_union_pair (analytic_union_pair (hL.image_of_continuous hLL) (hR.image_of_continuous hLR))
    (analytic_union_pair (hR.image_of_continuous hRL) (hU.image_of_continuous hRR))

end InvariantsUniversality.InvariantChoice.CompleteComponents
end
#print axioms InvariantsUniversality.InvariantChoice.CompleteComponents.edgeComponent_equivalence
#print axioms InvariantsUniversality.InvariantChoice.CompleteComponents.edgeComponent_analytic


@[expose] public section
open Set Function Filter Topology TopologicalSpace MeasureTheory
open InvariantsUniversality.Transport.SharpRepair
open InvariantsUniversality.InvariantChoice.ObservableOrder
open InvariantsUniversality.InvariantChoice.IntermediateAttainment
open scoped ENNReal Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.CompleteComponents
set_option maxHeartbeats 8500000

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def CompatibleBorelPair (R : Set (X×Y)) (A : Set X) (B : Set Y) : Prop :=
  MeasurableSet A ∧ MeasurableSet B ∧ ∀ z∈R,z.1∈A↔z.2∈B

def compatiblePairGap (μ : Measure X) (ν : Measure Y) (A : Set X) (B : Set Y) : ℝ :=
  |μ.real A-ν.real B|

def CompleteComponentsIdentity (R : Set (X×Y)) : Prop :=
  ∀ (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    ∃ (P : ObservableCoupling μ ν) (A : Set X) (B : Set Y),CompatibleBorelPair R A B ∧
      P.law.real Rᶜ=compatiblePairGap μ ν A B ∧
      (∀ V : ObservableCoupling μ ν,P.law.real Rᶜ≤V.law.real Rᶜ) ∧
      ∀ (C : Set X) (D : Set Y),CompatibleBorelPair R C D→
        compatiblePairGap μ ν C D≤compatiblePairGap μ ν A B

@[instance_reducible] def ComponentSigma (R : Set (X×Y)) : MeasurableSpace (X⊕Y) where
  MeasurableSet' U := @MeasurableSet (X⊕Y) Sum.instMeasurableSpace U ∧
    ∀ x y,EdgeComponent R x y→(x∈U↔y∈U)
  measurableSet_empty := ⟨MeasurableSet.empty,by simp⟩
  measurableSet_compl _ h := ⟨h.1.compl,fun x y e=>not_congr (h.2 x y e)⟩
  measurableSet_iUnion f h := ⟨MeasurableSet.iUnion fun n=>(h n).1,by
    intro x y e
    exact ⟨fun hx=>by obtain ⟨n,hn⟩ := mem_iUnion.mp hx; exact mem_iUnion.mpr ⟨n,((h n).2 x y e).mp hn⟩,
      fun hy=>by obtain ⟨n,hn⟩ := mem_iUnion.mp hy; exact mem_iUnion.mpr ⟨n,((h n).2 x y e).mpr hn⟩⟩⟩

theorem componentSigma_le (R : Set (X×Y)) : ComponentSigma R ≤ Sum.instMeasurableSpace :=
  fun _ h=>h.1

theorem componentSigma_edges (R : Set (X×Y)) : EdgeCompatible (ComponentSigma R) R :=
  fun _ h z hz=>h.2 (Sum.inl z.1) (Sum.inr z.2) hz

def PairEvent (A : Set X) (B : Set Y) : Set (X⊕Y) :=
  {x | Sum.elim (fun u=>u∈A) (fun v=>v∈B) x}

theorem pairEvent_measurable (R : Set (X×Y)) {A : Set X} {B : Set Y}
    (h : CompatibleBorelPair R A B) : @MeasurableSet (X⊕Y) (ComponentSigma R) (PairEvent A B) := by
  constructor
  · exact measurableSet_sum_iff.mpr ⟨h.1,h.2.1⟩
  · rintro (x|y) (u|v) H
    · rcases H with e|⟨y,h₁,h₂⟩
      · exact e ▸ Iff.rfl
      · exact (h.2.2 (x,y) h₁).trans (h.2.2 (u,y) h₂).symm
    · exact h.2.2 (x,v) H
    · exact (h.2.2 (u,y) H).symm
    · rcases H with e|⟨x,h₁,h₂⟩
      · exact e ▸ Iff.rfl
      · exact (h.2.2 (x,y) h₁).symm.trans (h.2.2 (x,v) h₂)

theorem splitEvent_compatible (R : Set (X×Y)) {U : Set (X⊕Y)}
    (hU : @MeasurableSet (X⊕Y) (ComponentSigma R) U) :
    CompatibleBorelPair R (Sum.inl ⁻¹' U) (Sum.inr ⁻¹' U) :=
  ⟨measurable_inl hU.1,measurable_inr hU.1,fun z hz=>hU.2 (Sum.inl z.1) (Sum.inr z.2) hz⟩

theorem split_trace_gap (R : Set (X×Y)) (μ : Measure X) (ν : Measure Y) {U : Set (X⊕Y)}
    (hU : @MeasurableSet (X⊕Y) (ComponentSigma R) U) :
    TraceGap (ComponentSigma R) μ ν U=compatiblePairGap μ ν (Sum.inl ⁻¹' U) (Sum.inr ⁻¹' U) := by
  simp only [TraceGap,compatiblePairGap,measureReal_def,LeftTrace,RightTrace,
    Measure.map_apply (leftTrace_map_measurable (ComponentSigma R) (componentSigma_le R)) hU,
    Measure.map_apply (rightTrace_map_measurable (ComponentSigma R) (componentSigma_le R)) hU]

theorem sum_borel_space [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y] :
    BorelSpace (X⊕Y) := by
  constructor
  apply le_antisymm
  · intro U hU
    obtain ⟨hX,hY⟩ := measurableSet_sum_iff.mp hU
    let _ : MeasurableSpace (X⊕Y) := borel (X⊕Y)
    let _ : BorelSpace (X⊕Y) := ⟨rfl⟩
    have hL : MeasurableSet ((Sum.inl : X→X⊕Y) '' (Sum.inl ⁻¹' U)) :=
      IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image' hX
    have hR : MeasurableSet ((Sum.inr : Y→X⊕Y) '' (Sum.inr ⁻¹' U)) :=
      IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image' hY
    have e : U=Sum.inl '' (Sum.inl ⁻¹' U) ∪ Sum.inr '' (Sum.inr ⁻¹' U) := by
      ext z
      constructor
      · cases z with
        | inl x => intro hz; exact Or.inl ⟨x,hz,rfl⟩
        | inr y => intro hz; exact Or.inr ⟨y,hz,rfl⟩
      · rintro (⟨_,hz,rfl⟩|⟨_,hz,rfl⟩) <;> exact hz
    rw [e]
    exact hL.union hR
  · intro U hU
    apply measurableSet_sum_iff.mpr
    constructor
    · rw [BorelSpace.measurable_eq (α:=X)]
      exact continuous_inl.borel_measurable hU
    · rw [BorelSpace.measurable_eq (α:=Y)]
      exact continuous_inr.borel_measurable hU

theorem components_universal_value [StandardBorelSpace X] [StandardBorelSpace Y]
    {R : Set (X×Y)} (hR : AnalyticPresentedSet R) (h : ThreeEdgeCompletion R) :
    IntermediateValue (ComponentSigma R) R := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  let _ : BorelSpace (X⊕Y) := sum_borel_space
  have hr : AnalyticSet R := analyticPresentedSet_exact.mp hR
  have hQ := edgeComponent_analytic R hr
  have he := edgeComponent_equivalence R h
  have hv : ObservableFormula R (EdgeComponent R) Sum.inl Sum.inr :=
    reflected_observable_formula R hr _ he.refl he.trans hQ Sum.inl Sum.inr measurable_inl measurable_inr
      (fun _ _ h=>h) (fun _ _ h=>h)
  have hRm : UnivMeasurableRelation R := fun p hP=>by
    let _ := hP
    exact analytic_nullMeasurableSet p hr
  let G := ComponentSigma R
  let _ : MeasurableSpace (X⊕Y) := Sum.instMeasurableSpace
  intro μ ν _ _
  obtain ⟨U,hUm,hUp,hEq,_⟩ := hv μ ν
  have hUg : @MeasurableSet (X⊕Y) G U :=
    ⟨hUm,fun x y e=>⟨fun hx=>hUp hx e,fun hy=>hUp hy (he.symm e)⟩⟩
  obtain ⟨_,⟨V,hV,hVG,hMax⟩⟩ := traceDistance_max_meet G (componentSigma_le R) μ ν
  have hLe : TraceDistance G μ ν≤ObservableInfimum μ ν R := by
    rw [←hVG]
    exact trace_gap_le_primal G (componentSigma_le R) R (componentSigma_edges R) μ ν V hV
  have eGap : ObservableGap μ ν Sum.inl Sum.inr U =
      (LeftTrace G μ).real U-(RightTrace G ν).real U := by
    simp only [ObservableGap,LeftTrace,RightTrace,measureReal_def,
      Measure.map_apply measurable_inl hUm,Measure.map_apply measurable_inr hUm,
      Measure.map_apply (leftTrace_map_measurable G (componentSigma_le R)) hUg,
      Measure.map_apply (rightTrace_map_measurable G (componentSigma_le R)) hUg]
  have hge : ObservableInfimum μ ν R≤TraceDistance G μ ν := by
    rw [hEq,eGap]
    exact (le_abs_self _).trans (hMax U hUg)
  exact (hLe.antisymm hge).trans (intermediateInfimum_observable μ ν R hRm).symm

theorem component_identity_of_three_edge [StandardBorelSpace X] [StandardBorelSpace Y]
    {R : Set (X×Y)} (hR : AnalyticPresentedSet R) (h : ThreeEdgeCompletion R) :
    CompleteComponentsIdentity R := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  have hr : AnalyticSet R := analyticPresentedSet_exact.mp hR
  have hRm : UnivMeasurableRelation R := fun p hP=>by
    let _ := hP
    exact analytic_nullMeasurableSet p hr
  intro μ ν _ _
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  have v := components_universal_value hR h
  have a := (printed_intermediate_attainment_10_6_1 (ComponentSigma R) (componentSigma_le R) R hRm).1.mp v
  obtain ⟨P,U,hU,hD,hEq,hOpt⟩ := a μ ν
  let A := Sum.inl ⁻¹' U
  let B := Sum.inr ⁻¹' U
  have hcost (p : ObservableCoupling μ ν) : IntermediateCost R p=p.law.real Rᶜ := by
    change 1-p.law.real R=p.law.real Rᶜ
    exact (observable_loss_complement μ ν R hr p).symm
  have heq := split_trace_gap R μ ν hU
  refine ⟨P,A,B,splitEvent_compatible R hU,?_,?_,?_⟩
  · rw [←hcost P,←heq]
    exact hEq.symm
  · intro V
    rw [←hcost P,←hcost V,hOpt,intermediateInfimum_observable μ ν R hRm,hcost V]
    exact observableInfimum_le V
  · intro C D hCD
    have hx := pairEvent_measurable R hCD
    have hz : TraceGap (ComponentSigma R) μ ν (PairEvent C D)=compatiblePairGap μ ν C D :=
      split_trace_gap R μ ν hx
    have hTop := (traceDistance_max_meet (ComponentSigma R) (componentSigma_le R) μ ν).2
    obtain ⟨_,_,_,hm⟩ := hTop
    exact hz ▸ (hm _ hx).trans_eq (hD.symm.trans heq)

theorem three_edge_of_component_identity {R : Set (X×Y)}
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] (h : CompleteComponentsIdentity R) :
    ThreeEdgeCompletion R := by
  intro x x' y y' hxy hx'y hx'y'
  by_contra hn
  let μ : Measure X := Measure.dirac x
  let ν : Measure Y := Measure.dirac y'
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac x))
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.dirac y'))
  obtain ⟨P,A,B,hAB,e,_,_⟩ := h μ ν
  have hp := observableCoupling_dirac_loss_one x y' hn P
  have hSame : x∈A↔y'∈B :=
    (hAB.2.2 (x,y) hxy).trans ((hAB.2.2 (x',y) hx'y).symm.trans (hAB.2.2 (x',y') hx'y'))
  have hgap : compatiblePairGap μ ν A B=0 := by
    change |(Measure.dirac x).real A-(Measure.dirac y').real B|=0
    simp only [measureReal_def,Measure.dirac_apply' _ hAB.1,Measure.dirac_apply' _ hAB.2.1]
    by_cases hx : x∈A
    · have hy := hSame.mp hx
      simp [indicator_of_mem hx,indicator_of_mem hy]
    · have hy := mt hSame.mpr hx
      simp [indicator_of_notMem hx,indicator_of_notMem hy]
  linarith

/-- The exact analytic complete-components criterion, with both extrema
over the original measures and the original compatible Borel pairs. -/
theorem printed_complete_components_10_6_2 [StandardBorelSpace X] [StandardBorelSpace Y]
    (R : Set (X×Y)) (hR : AnalyticPresentedSet R) :
    CompleteComponentsIdentity R ↔ ThreeEdgeCompletion R :=
  by
    let := upgradeStandardBorel X
    let := upgradeStandardBorel Y
    exact ⟨three_edge_of_component_identity,component_identity_of_three_edge hR⟩

end InvariantsUniversality.InvariantChoice.CompleteComponents
end
#print axioms InvariantsUniversality.InvariantChoice.CompleteComponents.printed_complete_components_10_6_2
