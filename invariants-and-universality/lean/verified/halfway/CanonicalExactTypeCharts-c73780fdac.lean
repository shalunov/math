module
public import CanonicalExactTypeCutMatrix
public import ExactTypedPhysicalRange
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
open InvariantsAndUniversality.MeasureGeometry.MarkedMatching
universe u
variable {Y : Type*} [MeasurableSpace Y] {X : Type u} [MeasurableSpace X]
variable {I : Type*} {G : I→Measure X} {p : X→Y} {μ : Measure Y} [IsFiniteMeasure μ]

theorem original_exact_type_chart_data (mp : Measurable p) [Nonempty I]
    (hG : ∀ i,(G i).map p=μ)
    (b : Cardinal.{u}→Y→Cardinal.{u}) (hb : PrintedExactTypeFields p G μ b) :
    ∃ a : Cardinal.{u}→Y→Cardinal.{u},
      (∀ κ,@Measurable Y Cardinal.{u} _ ⊤ (a κ)) ∧ (∀ κ,(range (a κ)).Countable) ∧
      (∀ κ,b κ=ᵐ[μ] a κ) ∧
      ∃ ν : ∀ κ,Measure (FibreOfCardinal κ),
        (∀ κ,IsProbabilityMeasure (ν κ)) ∧
        (∀ κ,(∃ x,0<a κ x)→(RelativeFibreShape.ofCardinal κ).Fair (ν κ)) ∧
        Nonempty (MarkedPositiveCoordinates G (canonicalRefOnOriginalBase μ a ν) p (fun _=>Prod.fst)) := by
  classical
  obtain ⟨P,hP⟩ := actual_original_fibre_bank p mp μ G hG
  obtain ⟨D⟩ := original_bank_has_fibre_deck P
  let A (κ : Cardinal.{u}) (i : fibreTypeSlot P κ) := P.domain i.1
  have e (κ : Cardinal.{u}) :
      ∃ F : ℕ→Set Y,(∀ n,MeasurableSet (F n)) ∧ Pairwise (Disjoint on F) ∧
        μ (⋃ n,F n)ᶜ=0 ∧ ∀ n,StableCount μ (A κ) (F n) := by
    obtain ⟨F,mF,_,dF,fF,sF⟩ := stable_count_partition μ (A κ) univ MeasurableSet.univ
    exact ⟨F,mF,dF,by simpa only [compl_eq_univ_sdiff] using fF,sF⟩
  choose F mF dF fF sF using e
  let a (κ : Cardinal.{u}) := slotField μ (A κ) (F κ)
  have cert (κ : Cardinal.{u}) := original_intrinsic_field_of_partition G P D hP
    (fun t=>t=κ) (F κ) (mF κ) (dF κ) (fF κ) (sF κ)
  refine ⟨a,fun κ=>(cert κ).1,fun κ=>(cert κ).2.1,fun κ=>(hb κ).unique _ (cert κ).1
    (cert κ).2.1 (cert κ).2.2.1,D.laws,D.prob,?_,?_⟩
  · rintro κ ⟨x,hx⟩
    exact D.fair_on_type _ (slotField_nonzero_implies_populated_type P κ (F κ) x hx)
  · exact original_canonical_marked_positive G P D hP F mF dF fF sF

omit [IsFiniteMeasure μ] in
theorem calibrated_canonical_cuts_have_fibre_isos
    {a b : Cardinal.{u}→Y→Cardinal.{u}}
    (C : TypedCutMatrix μ (canonicalTypeDomain a) (canonicalTypeDomain b)
      (fun i j : FullCanonicalSlot.{u}=>i.1=j.1))
    (ν η : ∀ κ,Measure (FibreOfCardinal κ))
    [∀ κ,IsProbabilityMeasure (ν κ)] [∀ κ,IsProbabilityMeasure (η κ)]
    (fa : ∀ κ,(∃ x,0<a κ x)→(RelativeFibreShape.ofCardinal κ).Fair (ν κ))
    (fb : ∀ κ,(∃ x,0<b κ x)→(RelativeFibreShape.ofCardinal κ).Fair (η κ)) :
    ∃ F : TypedPhysicalFactors C (fun i=>ν i.1) (fun j=>η j.1),
      ∀ i j,(C.cell i j).Nonempty→∃ e : FibreOfCardinal j.1≃ᵐFibreOfCardinal i.1,
        (e : FibreOfCardinal j.1→FibreOfCardinal i.1)=F.read i j := by
  classical
  let V (i : FullCanonicalSlot.{u}) := FibreOfCardinal i.1
  have con (i j : FullCanonicalSlot.{u}) (h : (C.cell i j).Nonempty) :
      ∃ e : V j≃ᵐV i,(η j.1).map e=ν i.1 := by
    obtain ⟨x,hx⟩ := h
    have h₁ := C.eligible i j ⟨x,hx⟩
    have nea : i.2.1≠0 := by
      intro ez
      exact (Ordinal.nonempty_toType_iff.1 ⟨i.2.2⟩) (Cardinal.ord_eq_zero.2 ez)
    have neb : j.2.1≠0 := by
      intro ez
      exact (Ordinal.nonempty_toType_iff.1 ⟨j.2.2⟩) (Cardinal.ord_eq_zero.2 ez)
    have ha : 0<a i.1 x := ((C.inside i j hx).1 : a i.1 x=i.2.1).symm ▸ pos_iff_ne_zero.2 nea
    have hb : 0<b j.1 x := ((C.inside i j hx).2 : b j.1 x=j.2.1).symm ▸ pos_iff_ne_zero.2 neb
    have core (s t : Cardinal.{u}) (he : s=t)
        (hν : (RelativeFibreShape.ofCardinal s).Fair (ν s))
        (hη : (RelativeFibreShape.ofCardinal t).Fair (η t)) :
        ∃ e : FibreOfCardinal t≃ᵐFibreOfCardinal s,(η t).map e=ν s := by
      subst t
      exact ⟨MeasurableEquiv.refl _,Measure.map_id.trans
        ((RelativeFibreShape.ofCardinal s).fair_unique_recovered _ _ hη hν)⟩
    exact core i.1 j.1 h₁ (fa _ ⟨x,ha⟩) (fb _ ⟨x,hb⟩)
  let f (i j : FullCanonicalSlot.{u}) : V j→V i :=
    if h : (C.cell i j).Nonempty then (con i j h).choose else fun _=>Classical.choice (FibreOfCardinal_nonempty i.1)
  have mf (i j : FullCanonicalSlot.{u}) : Measurable (f i j) := by
    by_cases h : (C.cell i j).Nonempty
    · simpa only [f,dite_eq_left h] using (con i j h).choose.measurable
    · simpa only [f,dite_eq_right h] using measurable_const
  refine ⟨⟨f,mf,?_⟩,?_⟩
  · intro i j
    by_cases h : (C.cell i j).Nonempty
    · have hp : (η j.1).map (f i j)=ν i.1 := by
        simpa only [f,dite_eq_left h] using (con i j h).choose_spec
      unfold productBasePiece
      rw [← Measure.map_prod_map _ _ measurable_id (mf i j),Measure.map_id,hp]
    · have he := not_nonempty_iff_eq_empty.mp h
      simp [productBasePiece,he]
  · intro i j h
    refine ⟨(con i j h).choose,?_⟩
    simp only [f,dite_eq_left h]

#print axioms original_exact_type_chart_data
#print axioms calibrated_canonical_cuts_have_fibre_isos
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
