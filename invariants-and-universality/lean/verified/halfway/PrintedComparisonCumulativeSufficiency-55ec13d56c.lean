module
public import PrintedComparisonPhysicalSplit
public import FairCardinalProjection
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
open InvariantsAndUniversality.MeasureGeometry.MarkedMatching
universe u
variable {Y : Type*} [MeasurableSpace Y] {S T : Type u} [MeasurableSpace S] [MeasurableSpace T]
variable {I J : Type*} {G : I→Measure S} {H : J→Measure T} {μ : Measure Y}
variable [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem whole_original_deck_coordinates {p : S→Y} {mp : Measurable p}
    (P : OriginalFibreBank p mp μ) (D : OriginalFibreDeck P)
    (hP : ∀ w : Measure S,IsFiniteMeasure w→(CountablyGeneratedAC G w↔CountablyGeneratedAC P.row w)) :
    Nonempty (MarkedPositiveCoordinates G (fun i=>productBasePiece μ (D.laws (P.type i)) (P.domain i))
      p (fun _=>Prod.fst)) := by
  let ref (i : P.slots) := productBasePiece μ (D.laws (P.type i)) (P.domain i)
  let read (i : P.slots) (x : S) := (p x,D.read (P.type i) ⟨i,rfl⟩ x)
  let C : ActualPrincipalChartBank P.row ref p (fun _=>Prod.fst) :=
    ⟨P.disjoint,read,fun j=>mp.prodMk (D.readable _ _),fun j=>D.complete _ _,fun j=>D.output _ _,
      mp,fun _=>measurable_fst,fun _=>rfl⟩
  let _ : ∀ i,IsFiniteMeasure (P.row i) := P.finite
  obtain ⟨L,_⟩ := actual_principal_marked_coordinates P.row ref p (fun _=>Prod.fst) C
  exact ⟨MarkedPositiveCoordinates_change_source G P.row hP ref (fun _=>Prod.fst) L⟩

def PrintedTailFields (p : S→Y) (G : I→Measure S) (base : Measure Y)
    (c : Cardinal.{u}→Y→Cardinal.{u}) : Prop :=
  ∀ κ,PrintedLocalCardinalField p base
    (fun j : IntrinsicGeneratedTypeFamily p G (fun a=>κ≤a)=>j.1) (c κ)

def PrintedExactTypeFields (p : S→Y) (G : I→Measure S) (base : Measure Y)
    (b : Cardinal.{u}→Y→Cardinal.{u}) : Prop :=
  ∀ κ,PrintedLocalCardinalField p base
    (fun j : IntrinsicGeneratedTypeFamily p G (fun a=>a=κ)=>j.1) (b κ)

theorem original_cumulative_fields_admit_common_bank {p : S→Y} {mp : Measurable p}
    (P : OriginalFibreBank p mp μ) (D : OriginalFibreDeck P)
    (hP : ∀ w : Measure S,IsFiniteMeasure w→(CountablyGeneratedAC G w↔CountablyGeneratedAC P.row w))
    (c : Cardinal.{u}→Y→Cardinal.{u}) (hc : PrintedTailFields p G μ c) :
    ∃ F : ℕ→Set Y,(∀ n,MeasurableSet (F n)) ∧ Pairwise (Disjoint on F) ∧ μ (⋃ n,F n)ᶜ=0 ∧
      (∀ n,StableAllTailCounts μ P.domain P.type (F n)) ∧
      ∀ κ,c κ=ᵐ[μ] tailField μ P.domain P.type F κ := by
  obtain ⟨F,mF,_,dF,cF,stF⟩ := all_tail_count_patch_partition μ P.domain P.type univ MeasurableSet.univ
  have co : μ (⋃ n,F n)ᶜ=0 := (compl_eq_univ_sdiff _).symm ▸ cF
  refine ⟨F,mF,dF,co,stF,fun κ=>?_⟩
  have cert := original_intrinsic_field_of_partition G P D hP (fun a=>κ≤a) F mF dF co (fun n=>stF n κ)
  exact (hc κ).unique _ cert.1 cert.2.1 cert.2.2.1

theorem printed_11_4_2_c_sufficiency (p : S→Y) (mp : Measurable p) (q : T→Y) (mq : Measurable q)
    [Nonempty I] [Nonempty J] (hG : ∀ i,(G i).map p=μ) (hH : ∀ j,(H j).map q=μ)
    (cG cH : Cardinal.{u}→Y→Cardinal.{u})
    (hcG : PrintedTailFields p G μ cG) (hcH : PrintedTailFields q H μ cH)
    (h : ∀ κ,∀ᵐ x∂μ,cG κ x≤cH κ x) :
    Nonempty (ActualMarkedPositiveSplit G H p q) := by
  classical
  obtain ⟨P,hP⟩ := actual_original_fibre_bank p mp μ G hG
  obtain ⟨R,hR⟩ := actual_original_fibre_bank q mq μ H hH
  obtain ⟨PD⟩ := original_bank_has_fibre_deck P
  obtain ⟨RD⟩ := original_bank_has_fibre_deck R
  obtain ⟨L⟩ := whole_original_deck_coordinates P PD hP
  obtain ⟨M⟩ := whole_original_deck_coordinates R RD hR
  obtain ⟨F,mF,dF,fF,sF,hF⟩ := original_cumulative_fields_admit_common_bank P PD hP cG hcG
  obtain ⟨E,mE,dE,fE,sE,hE⟩ := original_cumulative_fields_admit_common_bank R RD hR cH hcH
  have hFE (κ : Cardinal.{u}) :
      ∀ᵐ x∂μ,tailField μ P.domain P.type F κ x≤tailField μ R.domain R.type E κ x := by
    filter_upwards [hF κ,hE κ,h κ] with x hx hy hl
    exact hx ▸ hy ▸ hl
  obtain ⟨C⟩ := cumulative_comparison_has_actual_matching μ P.domain P.measurable_domain P.type
    R.domain R.measurable_domain R.type F E mF mE dF dE fF fE sF sE hFE
  let ν (i : P.slots) := PD.laws (P.type i)
  let η (j : R.slots) := RD.laws (R.type j)
  let _ : ∀ i,IsProbabilityMeasure (ν i) := fun i=>PD.prob (P.type i)
  let _ : ∀ j,IsProbabilityMeasure (η j) := fun j=>RD.prob (R.type j)
  have hread (i : P.slots) (j : R.slots) (hij : P.type i≤R.type j) :
      ∃ f : FibreOfCardinal (R.type j)→FibreOfCardinal (P.type i),Measurable f ∧ (η j).map f=ν i :=
    fair_cardinal_projection hij (homogeneous_type_zero_or_infinite (P.homogeneous i)) (η j) (ν i)
      (RD.fair_on_type _ ⟨⟨j,rfl⟩⟩) (PD.fair_on_type _ ⟨⟨i,rfl⟩⟩)
  obtain ⟨f⟩ := typed_physical_factors_from_eligible C ν η
    (fun i=>Classical.choice (FibreOfCardinal_nonempty (P.type i))) hread
  let z : I := Classical.choice inferInstance
  let law : SourcePositiveL1 G :=
    ⟨G z,measure_solidHull_finite mp ((hG z).le),CountablyGeneratedAC.generator G z⟩
  exact actual_marked_positive_split_from_cuts C f L M law (hG z)

#print axioms printed_11_4_2_c_sufficiency
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
