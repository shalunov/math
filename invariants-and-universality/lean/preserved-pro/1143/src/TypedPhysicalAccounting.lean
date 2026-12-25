module
public import TypedPhysicalFactors
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
open InvariantsAndUniversality.MeasureGeometry.MarkedMatching
universe u
variable {Y : Type*} [MeasurableSpace Y] {I J : Type u}
variable {Z : I→Type*} {W : J→Type*} [∀ i,MeasurableSpace (Z i)] [∀ j,MeasurableSpace (W j)]
variable {μ : Measure Y} [IsFiniteMeasure μ] {D : I→Set Y} {A : J→Set Y} {Q : I→J→Prop}
variable (C : TypedCutMatrix μ D A Q) {ν : ∀ i,Measure (Z i)} {η : ∀ j,Measure (W j)}
variable [∀ i,IsProbabilityMeasure (ν i)] [∀ j,IsProbabilityMeasure (η j)]
variable (F : TypedPhysicalFactors C ν η)

def markedFamilyMarginal {K : Type*} {V : K→Type*} [∀ k,MeasurableSpace (V k)]
    (v : ∀ k,Measure (Y×V k)) : Measure Y := Measure.sum (fun k=>(v k).map Prod.fst)

theorem markedFamilyMarginal_mass {K : Type*} {V : K→Type*} [∀ k,MeasurableSpace (V k)]
    (v : ∀ k,Measure (Y×V k)) :
    markedFamilyMarginal v univ=∑' k,v k univ := by
  simp [markedFamilyMarginal,Measure.sum_apply,Measure.map_apply measurable_fst MeasurableSet.univ]

theorem typedFamilyInsert_mark (v : ∀ i,Measure (Y×Z i)) [∀ i,IsFiniteMeasure (v i)]
    (hv : ∀ i,v i≪productBasePiece μ (ν i) (D i)) :
    markedFamilyMarginal (typedFamilyInsert C F v)=markedFamilyMarginal v := by
  have e (i : I) (j : J) :
      (physicalFactorLift (Prod.map id (F.read i j))
        (productBasePiece μ (η j) (C.cell i j)) ((v i).restrict (Prod.fst⁻¹' C.cell i j))).map Prod.fst =
      ((v i).restrict (Prod.fst⁻¹' C.cell i j)).map Prod.fst := by
    let _ : IsFiniteMeasure (productBasePiece μ (η j) (C.cell i j)) := by
      unfold productBasePiece
      infer_instance
    have ac : (v i).restrict (Prod.fst⁻¹' C.cell i j) ≪
        (productBasePiece μ (η j) (C.cell i j)).map (Prod.map id (F.read i j)) := by
      rw [F.law i j]
      exact marked_restrict_ac (ν i) _ (hv i) subset_rfl (C.meas i j)
    exact physicalFactorLift_mark (measurable_id.prodMap (F.measurable i j)) _ _ ac _ measurable_fst
  unfold markedFamilyMarginal typedFamilyInsert
  simp only [Measure.map_sum measurable_fst.aemeasurable,e]
  rw [Measure.sum_comm]
  apply congrArg Measure.sum
  funext i
  rw [← Measure.map_sum measurable_fst.aemeasurable]
  exact congrArg (Measure.map Prod.fst) (marked_row_sum_restrict_of_aE_cover (ν i) (v i) (hv i)
    (C.cell i) (C.meas i) (C.row_disjoint i) (C.row_countable i) (C.row_full i))

def typedUnusedCells (j : J) : Set Y := (⋃ i,C.cell i j)ᶜ

omit [IsFiniteMeasure μ] in
theorem typedUsedCells_measurable (j : J) : MeasurableSet (⋃ i,C.cell i j) := by
  classical
  let K := {i | (C.cell i j).Nonempty}
  let _ : Countable K := (C.col_countable j).to_subtype
  have he : (⋃ i,C.cell i j)=⋃ i : K,C.cell i.1 j := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨i,x,hi⟩,hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i.1,hi⟩
  rw [he]
  exact MeasurableSet.iUnion (fun i=>C.meas i.1 j)

omit [IsFiniteMeasure μ] in
theorem typedUnusedCells_measurable (j : J) : MeasurableSet (typedUnusedCells C j) :=
  (typedUsedCells_measurable C j).compl

def typedUnusedMarginal (v : ∀ j,Measure (Y×W j)) : Measure Y :=
  markedFamilyMarginal (fun j=>(v j).restrict (Prod.fst ⁻¹' typedUnusedCells C j))

omit [IsFiniteMeasure μ] in
theorem typed_used_plus_unused_single (v : ∀ j,Measure (Y×W j)) (j : J) :
    (Measure.sum fun i=>(v j).restrict (Prod.fst⁻¹' C.cell i j))+
      (v j).restrict (Prod.fst⁻¹' typedUnusedCells C j)=v j := by
  classical
  let K := {i | (((Prod.fst : Y×W j→Y)⁻¹' C.cell i j) : Set (Y×W j)).Nonempty}
  have c : {i | (((Prod.fst : Y×W j→Y)⁻¹' C.cell i j) : Set (Y×W j)).Nonempty}.Countable :=
    (C.col_countable j).mono (fun _ h=>by obtain ⟨x,hx⟩ := h; exact ⟨x.1,hx⟩)
  let _ : Countable K := c.to_subtype
  have he : (⋃ i : K,(Prod.fst : Y×W j→Y) ⁻¹' C.cell i.1 j)=Prod.fst⁻¹' (⋃ i,C.cell i j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i.1,hi⟩
    · intro hx
      change x.1 ∈ ⋃ i,C.cell i j at hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨i,x,hi⟩,hi⟩
  rw [sum_restrict_eq_countable_support (fun i=>(Prod.fst : Y×W j→Y) ⁻¹' C.cell i j) (fun _=>v j)]
  change (Measure.sum fun i : K=>(v j).restrict (Prod.fst⁻¹' C.cell i.1 j))+_ = _
  rw [← Measure.restrict_iUnion (fun _ _ h=>(C.col_disjoint j (Subtype.val_injective.ne h)).preimage _)
      (fun _=>measurable_fst (C.meas _ _)),he]
  unfold typedUnusedCells
  rw [preimage_compl,Measure.restrict_add_restrict_compl (measurable_fst (typedUsedCells_measurable C j))]

omit [IsFiniteMeasure μ] [∀ i,IsProbabilityMeasure (ν i)] [∀ j,IsProbabilityMeasure (η j)] in
theorem typedFamilyRead_marginal_account (v : ∀ j,Measure (Y×W j)) :
    markedFamilyMarginal (typedFamilyRead C F v)+typedUnusedMarginal C v=markedFamilyMarginal v := by
  have e (i : I) (j : J) : (((v j).restrict (Prod.fst⁻¹' C.cell i j)).map
      (Prod.map id (F.read i j))).map Prod.fst =
      ((v j).restrict (Prod.fst⁻¹' C.cell i j)).map Prod.fst :=
    Measure.map_map measurable_fst (measurable_id.prodMap (F.measurable i j))
  unfold markedFamilyMarginal typedFamilyRead
  simp only [Measure.map_sum measurable_fst.aemeasurable,e]
  rw [Measure.sum_comm]
  unfold typedUnusedMarginal markedFamilyMarginal
  rw [Measure.sum_add_sum]
  apply congrArg Measure.sum
  funext j
  rw [← Measure.map_sum measurable_fst.aemeasurable,← Measure.map_add _ _ measurable_fst,
    typed_used_plus_unused_single C v j]

omit [∀ i,IsProbabilityMeasure (ν i)] in
theorem typedFamilyInsert_unused_zero (v : ∀ i,Measure (Y×Z i)) :
    typedUnusedMarginal C (typedFamilyInsert C F v)=0 := by
  have one (j : J) : (typedFamilyInsert C F v j).restrict (Prod.fst ⁻¹' typedUnusedCells C j)=0 := by
    unfold typedFamilyInsert
    have ms : MeasurableSet ((Prod.fst : Y×W j→Y)⁻¹' typedUnusedCells C j) :=
      measurable_fst (typedUnusedCells_measurable C j)
    rw [Measure.restrict_sum _ ms]
    apply Measure.sum_eq_zero.2
    intro i
    have part := typedFamilyInsert_piece_carried C F v i j
    conv_lhs => rw [← part]
    rw [Measure.restrict_restrict ms]
    have ee : (Prod.fst : Y×W j→Y)⁻¹' typedUnusedCells C j ∩ Prod.fst⁻¹' C.cell i j=∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro x hx
      exact hx.1 (mem_iUnion.mpr ⟨i,hx.2⟩)
    simp [ee]
  unfold typedUnusedMarginal markedFamilyMarginal
  simp [one]

#print axioms typedFamilyInsert_mark
#print axioms typedFamilyRead_marginal_account
#print axioms typedFamilyInsert_unused_zero
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
