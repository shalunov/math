module
public import CanonicalExactTypeCharts
public import ActualOntoBandFromDisjointFill
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
universe u v
variable {Y : Type*} [MeasurableSpace Y] {X W : Type u} [MeasurableSpace X] [MeasurableSpace W]
variable {I J : Type*} {G : I→Measure X} {H : J→Measure W} {p : X→Y} {q : W→Y}
variable [∀ i,IsFiniteMeasure (G i)] [∀ j,IsFiniteMeasure (H j)]
variable {μ : Measure Y} [IsFiniteMeasure μ]

theorem equal_fibre_cuts_give_marked_onto_band
    {I' J' : Type v} {Z : I'→Type*} {V : J'→Type*}
    [∀ i,MeasurableSpace (Z i)] [∀ j,MeasurableSpace (V j)]
    {D : I'→Set Y} {A : J'→Set Y} {Q : I'→J'→Prop}
    (C : TypedCutMatrix μ D A Q)
    {ν : ∀ i,Measure (Z i)} {η : ∀ j,Measure (V j)}
    [∀ i,IsProbabilityMeasure (ν i)] [∀ j,IsProbabilityMeasure (η j)]
    (F : TypedPhysicalFactors C ν η)
    (iso : ∀ i j,(C.cell i j).Nonempty→∃ e : V j≃ᵐZ i,(e : V j→Z i)=F.read i j)
    (LG : MarkedPositiveCoordinates G (sourcePieceBank (μ:=μ) (D:=D) (ν:=ν)) p (fun _=>Prod.fst))
    (LH : MarkedPositiveCoordinates H (hostPieceBank (μ:=μ) (A:=A) (η:=η)) q (fun _=>Prod.fst))
    (fixLaw : SourcePositiveL1 G) (hfix : fixLaw.1.map p=μ) :
    Nonempty (ActualMarkedOntoBand G H p q) := by
  obtain ⟨B,spec⟩ := actual_marked_positive_split_from_cuts_with_coordinates C F LG LH fixLaw hfix
  apply actual_onto_band_from_disjoint_fill LG.source_measurable LH.source_measurable B
  intro y
  let w := LH.equiv y
  let x := LG.equiv.symm (typedCoordinateRead C F w)
  let rem (j : J') := (w.1 j).restrict (Prod.fst⁻¹' typedUnusedCells C j)
  let L : CoordinatePositiveL1 (hostPieceBank (μ:=μ) (A:=A) (η:=η)) :=
    ⟨rem,fun j=>Measure.restrict_le_self.absolutelyContinuous.trans (w.2.1 j),
      ne_top_of_le_ne_top w.2.2 (ENNReal.tsum_le_tsum fun j=>Measure.restrict_le_self _ )⟩
  let r := LH.equiv.symm L
  have ex : LG.equiv x=typedCoordinateRead C F w := LG.equiv.apply_symm_apply _
  have er : LH.equiv r=L := LH.equiv.apply_symm_apply _
  refine ⟨x,r.1,?_,?_⟩
  · have ey : y=(B.insert x).add r := by
      apply LH.equiv.injective
      apply Subtype.ext
      rw [LH.add,spec,ex,er]
      funext j
      let _ := positiveCoordinate_component_finite w
      change w.1 j=typedFamilyInsert C F (typedFamilyRead C F w.1) j+rem j
      rw [typedFamilyInsert_read_exact_used C F w.1 w.2.1 iso j]
      change w.1 j=(w.1 j).restrict (Prod.fst⁻¹' (⋃ i,C.cell i j))+
        (w.1 j).restrict ((Prod.fst : Y×V j→Y)⁻¹' ⋃ i,C.cell i j)ᶜ
      exact (Measure.restrict_add_restrict_compl (measurable_fst (typedUsedCells_measurable C j))).symm
    exact congrArg Subtype.val ey
  · intro z
    apply (LH.disjoint _ _).2
    rw [er,spec]
    exact typedFamilyInsert_singular_unused C F (LG.equiv z).1 w.1

theorem printed_11_4_2_b_sufficiency [Nonempty I] [Nonempty J]
    (mp : Measurable p) (mq : Measurable q) (hG : ∀ i,(G i).map p=μ) (hH : ∀ j,(H j).map q=μ)
    (bG bH : Cardinal.{u}→Y→Cardinal.{u}) (hbG : PrintedExactTypeFields p G μ bG)
    (hbH : PrintedExactTypeFields q H μ bH) (h : ∀ κ,∀ᵐ x∂μ,bG κ x≤bH κ x) :
    Nonempty (ActualMarkedOntoBand G H p q) := by
  classical
  obtain ⟨a,ma,ca,ea,ν,pν,fa,⟨LG⟩⟩ := original_exact_type_chart_data mp hG bG hbG
  obtain ⟨b,mb,cb,eb,η,pη,fb,⟨LH⟩⟩ := original_exact_type_chart_data mq hH bH hbH
  let _ := pν
  let _ := pη
  have hab (κ : Cardinal.{u}) : ∀ᵐ x∂μ,a κ x≤b κ x := by
    filter_upwards [ea κ,eb κ,h κ] with x ha hb h
    exact ha ▸ hb ▸ h
  obtain ⟨C⟩ := canonical_exact_type_one_sided_matrix μ a b ma mb ca cb hab
  obtain ⟨F,iso⟩ := calibrated_canonical_cuts_have_fibre_isos C ν η fa fb
  let i₀ : I := Classical.choice inferInstance
  let f : SourcePositiveL1 G := ⟨G i₀,inferInstance,CountablyGeneratedAC.generator G i₀⟩
  exact equal_fibre_cuts_give_marked_onto_band C F iso LG LH f (hG i₀)

theorem printed_11_4_2_b_iff_onto_band [Nonempty I] [Nonempty J]
    (mp : Measurable p) (mq : Measurable q) (hG : ∀ i,(G i).map p=μ) (hH : ∀ j,(H j).map q=μ)
    (bG bH : Cardinal.{u}→Y→Cardinal.{u}) (hbG : PrintedExactTypeFields p G μ bG)
    (hbH : PrintedExactTypeFields q H μ bH) :
    (∀ κ,∀ᵐ x∂μ,bG κ x≤bH κ x)↔Nonempty (ActualMarkedOntoBand G H p q) :=
  ⟨printed_11_4_2_b_sufficiency mp mq hG hH _ _ hbG hbH,
    fun ⟨M⟩=>printed_11_4_2_b_necessity M mp mq hH _ _ hbG hbH⟩

#print axioms printed_11_4_2_b_sufficiency
#print axioms printed_11_4_2_b_iff_onto_band
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
