module
public import PrintedComparisonFaceFinal
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal Topology
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
universe u
variable {X W : Type u} {Y I J : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
variable {G : I→Measure X} {H : J→Measure W} {p : X→Y} {q : W→Y} {μ : Measure Y}

theorem exact_type_matched_references [IsFiniteMeasure μ]
    {a b : Cardinal.{u}→Y→Cardinal.{u}}
    {ν η : ∀ κ,Measure (FibreOfCardinal κ)}
    [∀ κ,IsProbabilityMeasure (ν κ)] [∀ κ,IsProbabilityMeasure (η κ)]
    (eq : ∀ κ,a κ=ᵐ[μ] b κ)
    (fa : ∀ κ,(∃ x,0<a κ x)→(RelativeFibreShape.ofCardinal κ).Fair (ν κ))
    (fb : ∀ κ,(∃ x,0<b κ x)→(RelativeFibreShape.ofCardinal κ).Fair (η κ)) :
    canonicalRefOnOriginalBase μ a ν=canonicalRefOnOriginalBase μ b η := by
  funext i
  unfold canonicalRefOnOriginalBase
  let A := {x | a i.1 x=i.2.1}
  let B := {x | b i.1 x=i.2.1}
  have hab : A=ᵐ[μ] B := (eq i.1).mono fun x e=>by simp [A,B,e]
  have he : μ.restrict A=μ.restrict B := Measure.restrict_congr_set hab
  change (μ.restrict A).prod (ν i.1)=(μ.restrict B).prod (η i.1)
  by_cases hm : μ.restrict A=0
  · simp [hm,← he]
  have ma : A.Nonempty := by
    by_contra hh
    exact hm (by rw [not_nonempty_iff_eq_empty.1 hh,Measure.restrict_empty])
  have mb : B.Nonempty := by
    by_contra hh
    exact hm (by rw [he,not_nonempty_iff_eq_empty.1 hh,Measure.restrict_empty])
  have ne : i.2.1≠0 := by
    intro hz
    exact (Ordinal.nonempty_toType_iff.1 ⟨i.2.2⟩) (Cardinal.ord_eq_zero.2 hz)
  obtain ⟨x,hx⟩ := ma
  obtain ⟨y,hy⟩ := mb
  have e := (RelativeFibreShape.ofCardinal i.1).fair_unique_recovered _ _
    (fa _ ⟨x,(show a i.1 x=i.2.1 from hx).symm ▸ pos_iff_ne_zero.2 ne⟩)
    (fb _ ⟨y,(show b i.1 y=i.2.1 from hy).symm ▸ pos_iff_ne_zero.2 ne⟩)
  rw [he,e]

theorem common_coordinates_give_surjective_split {K : Type*} {Z : K→Type*}
    [∀ k,MeasurableSpace (Z k)] (m : ∀ k,Measure (Z k)) (z : ∀ k,Z k→Y)
    (P : MarkedPositiveCoordinates G m p z) (Q : MarkedPositiveCoordinates H m q z) :
    ∃ S : ActualMarkedPositiveSplit G H p q,Function.Surjective S.insert := by
  let F := P.equiv.trans Q.equiv.symm
  have e (v : SourcePositiveL1 G) : Q.equiv (F v)=P.equiv v :=
    Q.equiv.apply_symm_apply _
  have e' (v : SourcePositiveL1 H) : P.equiv (F.symm v)=Q.equiv v :=
    P.equiv.apply_symm_apply _
  refine ⟨⟨F,F.symm,F.symm_apply_apply,?_,?_,?_,?_,?_,?_,?_⟩,F.surjective⟩
  · intro a b
    apply Q.equiv.injective
    apply Subtype.ext
    rw [e,Q.add,e,e,P.add]
  · intro c a
    apply Q.equiv.injective
    apply Subtype.ext
    rw [e,Q.smul,e,P.smul]
  · intro a b
    apply P.equiv.injective
    apply Subtype.ext
    rw [e',P.add,e',e',Q.add]
  · intro c a
    apply P.equiv.injective
    apply Subtype.ext
    rw [e',P.smul,e',Q.smul]
  · intro a
    exact (Q.marked (F a)).symm.trans ((congrArg (fun t : CoordinatePositiveL1 m=>Measure.sum (fun j=>(t.1 j).map (z j))) (e a)).trans (P.marked a))
  · intro a
    exact (P.marked (F.symm a)).symm.trans ((congrArg (fun t : CoordinatePositiveL1 m=>Measure.sum (fun j=>(t.1 j).map (z j))) (e' a)).trans (Q.marked a))
  · intro a b h
    apply (Q.disjoint _ _).2
    rw [e,e]
    exact (P.disjoint _ _).1 h

theorem printed_11_4_2_equal_b_gives_bijective_split [Nonempty I] [Nonempty J]
    [∀ i,IsFiniteMeasure (G i)] [∀ j,IsFiniteMeasure (H j)]
    (mp : Measurable p) (mq : Measurable q) (μ : Measure Y) [IsFiniteMeasure μ]
    (hm : ∀ i,(G i).map p=μ) (ht : ∀ j,(H j).map q=μ)
    (bG bH : Cardinal.{u}→Y→Cardinal.{u})
    (hG : PrintedExactTypeFields p G μ bG) (hH : PrintedExactTypeFields q H μ bH)
    (h : ∀ τ,bG τ=ᵐ[μ] bH τ) :
    ∃ S : ActualMarkedPositiveSplit G H p q,Function.Surjective S.insert := by
  obtain ⟨a,_,_,ea,ν,pν,fa,⟨LG⟩⟩ := original_exact_type_chart_data mp hm bG hG
  obtain ⟨b,_,_,eb,η,pη,fb,⟨LH⟩⟩ := original_exact_type_chart_data mq ht bH hH
  let _ := pν
  let _ := pη
  have eq (τ : Cardinal.{u}) : a τ=ᵐ[μ] b τ := (ea τ).symm.trans ((h τ).trans (eb τ))
  have e := exact_type_matched_references eq fa fb
  rw [← e] at LH
  exact common_coordinates_give_surjective_split _ _ LG LH

#print axioms printed_11_4_2_equal_b_gives_bijective_split
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
