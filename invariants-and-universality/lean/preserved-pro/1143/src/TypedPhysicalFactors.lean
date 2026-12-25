module
public import GlobalTypedCutMatrix
public import PhysicalFactorDensity
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
open InvariantsAndUniversality.MeasureGeometry.MarkedMatching
universe u
variable {Y : Type*} [MeasurableSpace Y] {I J : Type u}
variable {Z : I→Type*} {W : J→Type*} [∀ i,MeasurableSpace (Z i)] [∀ j,MeasurableSpace (W j)]
variable {μ : Measure Y} [IsFiniteMeasure μ] {D : I→Set Y} {A : J→Set Y} {Q : I→J→Prop}

def productBasePiece (μ : Measure Y) {T : Type*} [MeasurableSpace T]
    (ν : Measure T) (C : Set Y) : Measure (Y×T) :=
  (μ.restrict C).prod ν

theorem productBasePiece_restriction {T : Type*} [MeasurableSpace T] (ν : Measure T)
    [IsProbabilityMeasure ν] {C D : Set Y} (mC : MeasurableSet C) (hCD : C⊆D) :
    (productBasePiece μ ν D).restrict (Prod.fst⁻¹' C)=productBasePiece μ ν C := by
  have eq : (Prod.fst : Y×T→Y) ⁻¹' C=C ×ˢ (univ : Set T) := by
    ext x
    simp
  unfold productBasePiece
  rw [eq,← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict mC,
    inter_eq_left.2 hCD]

structure TypedPhysicalFactors (C : TypedCutMatrix μ D A Q)
    (ν : ∀ i,Measure (Z i)) (η : ∀ j,Measure (W j)) where
  read : ∀ i j,W j→Z i
  measurable : ∀ i j,Measurable (read i j)
  law : ∀ i j,(productBasePiece μ (η j) (C.cell i j)).map (Prod.map id (read i j)) =
      productBasePiece μ (ν i) (C.cell i j)

omit [IsFiniteMeasure μ] in
theorem typed_physical_factors_from_eligible (C : TypedCutMatrix μ D A Q)
    (ν : ∀ i,Measure (Z i)) (η : ∀ j,Measure (W j))
    [∀ j,IsProbabilityMeasure (η j)] (z : ∀ i,Z i)
    (h : ∀ i j,Q i j→∃ f : W j→Z i,Measurable f ∧ (η j).map f=ν i) :
    Nonempty (TypedPhysicalFactors C ν η) := by
  classical
  let F (i : I) (j : J) : W j→Z i := if he : Q i j then (h i j he).choose else fun _=>z i
  have mf (i : I) (j : J) : Measurable (F i j) := by
    by_cases he : Q i j
    · simpa only [F,dite_eq_left he] using (h i j he).choose_spec.1
    · simpa only [F,dite_eq_right he] using measurable_const (a:=z i)
  refine ⟨⟨F,mf,fun i j=>?_⟩⟩
  by_cases he : Q i j
  · have e : (η j).map (F i j)=ν i := by simpa only [F,dite_eq_left he] using (h i j he).choose_spec.2
    unfold productBasePiece
    rw [← Measure.map_prod_map _ _ measurable_id (mf i j),Measure.map_id,e]
  · have e : C.cell i j=∅ := not_nonempty_iff_eq_empty.mp (mt (C.eligible i j) he)
    simp [productBasePiece,e]

variable (C : TypedCutMatrix μ D A Q) {ν : ∀ i,Measure (Z i)} {η : ∀ j,Measure (W j)}
variable [∀ i,IsProbabilityMeasure (ν i)] [∀ j,IsProbabilityMeasure (η j)]
variable (F : TypedPhysicalFactors C ν η)

def typedFamilyInsert (v : ∀ i,Measure (Y×Z i)) (j : J) : Measure (Y×W j) :=
  Measure.sum fun i=>physicalFactorLift (Prod.map id (F.read i j))
    (productBasePiece μ (η j) (C.cell i j)) ((v i).restrict (Prod.fst⁻¹' C.cell i j))

def typedFamilyRead (v : ∀ j,Measure (Y×W j)) (i : I) : Measure (Y×Z i) :=
  Measure.sum fun j=>((v j).restrict (Prod.fst⁻¹' C.cell i j)).map (Prod.map id (F.read i j))

omit [∀ i,IsProbabilityMeasure (ν i)] in
theorem typedFamilyInsert_ac (v : ∀ i,Measure (Y×Z i)) (j : J) :
    typedFamilyInsert C F v j≪productBasePiece μ (η j) (A j) := by
  apply Measure.absolutelyContinuous_sum_left
  intro i
  apply (physicalFactorLift_ac _ _ _).trans
  rw [← productBasePiece_restriction (η j) (C.meas i j) ((C.inside i j).trans inter_subset_right)]
  exact Measure.restrict_le_self.absolutelyContinuous

theorem typedFamilyRead_ac (v : ∀ j,Measure (Y×W j))
    (hv : ∀ j,v j≪productBasePiece μ (η j) (A j)) (i : I) :
    typedFamilyRead C F v i≪productBasePiece μ (ν i) (D i) := by
  apply Measure.absolutelyContinuous_sum_left
  intro j
  let f : Y×W j→Y×Z i := Prod.map id (F.read i j)
  have mf : Measurable f := measurable_id.prodMap (F.measurable i j)
  have h0 : (v j).restrict (Prod.fst⁻¹' C.cell i j)≪productBasePiece μ (η j) (C.cell i j) :=
    marked_restrict_ac (η j) _ (hv j) subset_rfl (C.meas i j)
  have h1 : ((v j).restrict (Prod.fst⁻¹' C.cell i j)).map f≪
      (productBasePiece μ (η j) (C.cell i j)).map f := by
    refine Measure.AbsolutelyContinuous.mk fun S mS hS=>?_
    rw [Measure.map_apply mf mS] at hS ⊢
    exact h0 hS
  change ((v j).restrict (Prod.fst⁻¹' C.cell i j)).map f≪productBasePiece μ (ν i) (D i)
  change ((v j).restrict (Prod.fst⁻¹' C.cell i j)).map f≪
    (productBasePiece μ (η j) (C.cell i j)).map (Prod.map id (F.read i j)) at h1
  rw [F.law i j] at h1
  apply h1.trans
  rw [← productBasePiece_restriction (ν i) (C.meas i j) ((C.inside i j).trans inter_subset_left)]
  exact Measure.restrict_le_self.absolutelyContinuous

omit [∀ i,IsProbabilityMeasure (ν i)] in
theorem typedFamilyInsert_piece_carried (v : ∀ i,Measure (Y×Z i)) (i : I) (j : J) :
    Measure.restrict (physicalFactorLift (Prod.map id (F.read i j))
      (productBasePiece μ (η j) (C.cell i j)) ((v i).restrict (Prod.fst⁻¹' C.cell i j)))
      (Prod.fst⁻¹' C.cell i j) =
     physicalFactorLift (Prod.map id (F.read i j))
      (productBasePiece μ (η j) (C.cell i j)) ((v i).restrict (Prod.fst⁻¹' C.cell i j)) := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply (physicalFactorLift_ac _ _ _).ae_le
  apply ae_iff.2
  change productBasePiece μ (η j) (C.cell i j) ((Prod.fst : Y×W j→Y)⁻¹' C.cell i j)ᶜ=0
  rw [← productBasePiece_restriction (η j) (C.meas i j) (D:=C.cell i j) subset_rfl]
  rw [Measure.restrict_apply (measurable_fst (C.meas i j)).compl,compl_inter_self,measure_empty]

theorem typedFamilyRead_insert (v : ∀ i,Measure (Y×Z i)) [∀ i,IsFiniteMeasure (v i)]
    (hv : ∀ i,v i≪productBasePiece μ (ν i) (D i)) :
    typedFamilyRead C F (typedFamilyInsert C F v)=v := by
  funext i
  have eq (j : J) : ((typedFamilyInsert C F v j).restrict (Prod.fst⁻¹' C.cell i j)).map
      (Prod.map id (F.read i j)) = (v i).restrict (Prod.fst⁻¹' C.cell i j) := by
    let U (l : I) : Set (Y×W j) := Prod.fst⁻¹' C.cell l j
    let k (l : I) := physicalFactorLift (Prod.map id (F.read l j))
      (productBasePiece μ (η j) (C.cell l j)) ((v l).restrict (Prod.fst⁻¹' C.cell l j))
    have sum0 : typedFamilyInsert C F v j=Measure.sum (fun l=>(k l).restrict (U l)) := by
      unfold typedFamilyInsert
      apply congrArg Measure.sum
      funext l
      exact (typedFamilyInsert_piece_carried C F v l j).symm
    rw [sum0]
    change ((Measure.sum fun l=>(k l).restrict (U l)).restrict (U i)).map _=_
    rw [restr_sum_inter_unique U (fun l=>measurable_fst (C.meas l j))
      (fun _ _ h=>(C.col_disjoint j h).preimage _) k i]
    rw [typedFamilyInsert_piece_carried C F v i j]
    have ac : (v i).restrict (Prod.fst⁻¹' C.cell i j) ≪
        (productBasePiece μ (η j) (C.cell i j)).map (Prod.map id (F.read i j)) := by
      rw [F.law i j]
      exact marked_restrict_ac (ν i) _ (hv i) subset_rfl (C.meas i j)
    let _ : IsFiniteMeasure (productBasePiece μ (η j) (C.cell i j)) := by
      unfold productBasePiece
      infer_instance
    exact physicalFactorLift_readback (measurable_id.prodMap (F.measurable i j)) _ _ ac
  unfold typedFamilyRead
  simp only [eq]
  exact marked_row_sum_restrict_of_aE_cover (ν i) (v i) (hv i) _ (C.meas i)
    (C.row_disjoint i) (C.row_countable i) (C.row_full i)

#print axioms typed_physical_factors_from_eligible
#print axioms typedFamilyRead_insert
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
