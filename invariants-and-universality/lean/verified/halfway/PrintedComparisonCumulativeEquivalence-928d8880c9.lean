module
public import PrintedComparisonCumulativeNecessity
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal NNReal ENNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
universe u
variable {X W : Type u} {Y I J : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
variable {G : I→Measure X} {H : J→Measure W} {p : X→Y} {q : W→Y}
variable [∀ i,IsFiniteMeasure (G i)]

def extendMarkedConeMap (a : SourcePositiveL1 G→SourcePositiveL1 H)
    (ha : ∀ x y,a (x.add y)=(a x).add (a y))
    (hs : ∀ (c : ℝ≥0) x,a (x.smul c)=(a x).smul c) : PositiveBandArrow G H where
  map v := (a (wrapSourceProjection G v)).1
  finite := fun v _ _=>(a (wrapSourceProjection G v)).2.1
  mem := fun v _ _=>(a (wrapSourceProjection G v)).2.2
  add := by
    intro v w _ _
    have e : wrapSourceProjection G (v+w)=(wrapSourceProjection G v).add (wrapSourceProjection G w) :=
      Subtype.ext (finiteBandPart_add G v w)
    exact congrArg Subtype.val ((congrArg a e).trans (ha _ _))
  smul := by
    intro c v _
    have e : wrapSourceProjection G (c•v)=(wrapSourceProjection G v).smul c :=
      Subtype.ext (finiteBandPart_smul_nnreal G v c)
    exact congrArg Subtype.val ((congrArg a e).trans (hs _ _))

theorem extendMarkedConeMap_on (a : SourcePositiveL1 G→SourcePositiveL1 H)
    (ha : ∀ x y,a (x.add y)=(a x).add (a y))
    (hs : ∀ (c : ℝ≥0) x,a (x.smul c)=(a x).smul c)
    (v : Measure X) [IsFiniteMeasure v] (h : CountablyGeneratedAC G v) :
    (extendMarkedConeMap a ha hs).map v=(a ⟨v,inferInstance,h⟩).1 :=
  congrArg (fun t=> (a t).1) (wrapSourceProjection_fixed ⟨v,inferInstance,h⟩)

def ActualMarkedPositiveSplit.toMarkedBandLatticeArrow (D : ActualMarkedPositiveSplit G H p q) :
    MarkedBandLatticeArrow G H p q where
  arrow := extendMarkedConeMap D.insert D.insert_add D.insert_smul
  mark := by
    intro v _ h
    rw [extendMarkedConeMap_on _ _ _ v h]
    exact D.insert_mark ⟨v,inferInstance,h⟩
  singular := by
    intro a b _ _ ha hb h
    rw [extendMarkedConeMap_on _ _ _ a ha,extendMarkedConeMap_on _ _ _ b hb]
    exact D.insert_singular ⟨a,inferInstance,ha⟩ ⟨b,inferInstance,hb⟩ h

omit [∀ i,IsFiniteMeasure (G i)] in
theorem MarkedBandLatticeArrow.inf (M : MarkedBandLatticeArrow G H p q) (a b : Measure X)
    [IsFiniteMeasure a] [IsFiniteMeasure b] (ha : CountablyGeneratedAC G a) (hb : CountablyGeneratedAC G b) :
    M.arrow.map (a⊓b)=M.arrow.map a⊓M.arrow.map b := by
  let c := a⊓b
  let R := a-c
  let S := b-c
  have e1 : R+c=a := Measure.sub_add_cancel_of_le (show c≤a from inf_le_left)
  have e2 : S+c=b := Measure.sub_add_cancel_of_le (show c≤b from inf_le_right)
  have hd : R⟂ₘ S := by
    apply Measure.mutuallySingular_iff_disjoint.2
    apply disjoint_iff.2
    have le : c+(R⊓S)≤c+(0:Measure X) := by
      rw [add_zero]
      apply le_inf
      · rw [add_comm _ (R⊓S),← e1]
        exact add_le_add (show R⊓S≤R from inf_le_left) le_rfl
      · rw [add_comm _ (R⊓S),← e2]
        exact add_le_add (show R⊓S≤S from inf_le_right) le_rfl
    exact le_antisymm (Measure.le_of_add_le_add_left le) bot_le
  have hac := ha.mono (show c≤a from inf_le_left)
  let _ := M.arrow.finite c hac
  have hsep := M.singular R S (ha.mono Measure.sub_le) (hb.mono Measure.sub_le) hd
  have h1 := (M.arrow.add R c).symm.trans (finiteDecoder_congr (D:=M.arrow.map) _ _ e1)
  have h2 := (M.arrow.add S c).symm.trans (finiteDecoder_congr (D:=M.arrow.map) _ _ e2)
  rw [← h1,← h2,add_comm _ (M.arrow.map c),add_comm (M.arrow.map S) (M.arrow.map c)]
  exact (finite_measure_common_inf_of_singular _ _ _ hsep).symm

def MarkedIsometricLawFamily (G : I→Measure X) (H : J→Measure W) (p : X→Y) (q : W→Y)
    (μ : Measure Y) (S : I→Measure W) : Prop :=
    (∀ i,IsFiniteMeasure (S i) ∧ CountablyGeneratedAC H (S i) ∧ (S i).map q=μ) ∧
    MarkedBasePasting G S p q ∧
    ∀ i j,overlapDistance (S i) (S j)=overlapDistance (G i) (G j)

theorem ActualMarkedPositiveSplit.isometricFamily (D : ActualMarkedPositiveSplit G H p q)
    (mp : Measurable p) (mq : Measurable q) (μ : Measure Y) (hG : ∀ i,(G i).map p=μ) :
    ∃ S : I→Measure W,MarkedIsometricLawFamily G H p q μ S := by
  let A := D.toMarkedBandLatticeArrow
  let S (i : I) := A.arrow.map (G i)
  have mem (i : I) := CountablyGeneratedAC.generator G i
  refine ⟨S,fun i=>⟨A.arrow.finite _ (mem i),A.arrow.mem _ (mem i),(A.mark _ (mem i)).trans (hG i)⟩,?_,?_⟩
  · intro E mE i j k ek
    change A.arrow.map (G k)=(A.arrow.map (G i)).restrict (q⁻¹' E)+
      (A.arrow.map (G j)).restrict (q⁻¹' Eᶜ)
    rw [finiteDecoder_congr (D:=A.arrow.map) _ _ ek,A.arrow.add,
      A.base_cut mp mq _ (mem i) mE,A.base_cut mp mq _ (mem j) mE.compl]
  · intro i j
    have ac := (mem i).mono (inf_le_left : G i⊓G j≤G i)
    change (S i univ).toReal-((A.arrow.map (G i)⊓A.arrow.map (G j)) univ).toReal=_
    rw [← A.inf _ _ (mem i) (mem j),A.mass mp mq _ ac]
    unfold S overlapDistance
    rw [A.mass mp mq _ (mem i)]

theorem printed_11_4_2_c_iff_split
    [Nonempty I] [Nonempty J]
    (mp : Measurable p) (mq : Measurable q) (μ : Measure Y) [IsFiniteMeasure μ]
    (hG : ∀ i,(G i).map p=μ) (hH : ∀ j,(H j).map q=μ)
    (cG cH : Cardinal.{u}→Y→Cardinal.{u})
    (hcG : PrintedTailFields p G μ cG) (hcH : PrintedTailFields q H μ cH) :
    (∀ κ,∀ᵐ x∂μ,cG κ x≤cH κ x)↔Nonempty (ActualMarkedPositiveSplit G H p q) := by
  refine ⟨printed_11_4_2_c_sufficiency p mp q mq hG hH cG cH hcG hcH,?_⟩
  rintro ⟨D⟩
  exact printed_11_4_2_c_necessity D.toMarkedBandLatticeArrow mp mq hH cG cH hcG hcH

#print axioms printed_11_4_2_c_iff_split
#print axioms ActualMarkedPositiveSplit.isometricFamily
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
