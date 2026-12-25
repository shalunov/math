module
public import TypedPhysicalAccounting
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
open InvariantsAndUniversality.MeasureGeometry.MarkedMatching
universe u
variable {Y : Type*} [MeasurableSpace Y] {I J : Type u}
variable {Z : I→Type*} {W : J→Type*} [∀ i,MeasurableSpace (Z i)] [∀ j,MeasurableSpace (W j)]
variable {μ : Measure Y} [IsFiniteMeasure μ] {D : I→Set Y} {A : J→Set Y} {Q : I→J→Prop}
variable (C : TypedCutMatrix μ D A Q) {ν : ∀ i,Measure (Z i)} {η : ∀ j,Measure (W j)}
variable [∀ i,IsProbabilityMeasure (ν i)] [∀ j,IsProbabilityMeasure (η j)]
variable (F : TypedPhysicalFactors C ν η)

omit [∀ i,IsProbabilityMeasure (ν i)] in
theorem typedFamilyInsert_add (v w : ∀ i,Measure (Y×Z i))
    [∀ i,IsFiniteMeasure (v i)] [∀ i,IsFiniteMeasure (w i)] :
    typedFamilyInsert C F (v+w)=typedFamilyInsert C F v+typedFamilyInsert C F w := by
  funext j
  unfold typedFamilyInsert
  change (Measure.sum _) = Measure.sum _ + Measure.sum _
  rw [Measure.sum_add_sum]
  apply congrArg Measure.sum
  funext i
  simp only [Pi.add_apply,Measure.restrict_add]
  let _ : IsFiniteMeasure (productBasePiece μ (η j) (C.cell i j)) := by
    unfold productBasePiece
    infer_instance
  exact physicalFactorLift_add (measurable_id.prodMap (F.measurable i j)) _ _ _

omit [∀ i,IsProbabilityMeasure (ν i)] in
theorem typedFamilyInsert_smul (a : ℝ≥0) (v : ∀ i,Measure (Y×Z i))
    [∀ i,IsFiniteMeasure (v i)] :
    typedFamilyInsert C F (a•v)=a•typedFamilyInsert C F v := by
  funext j
  unfold typedFamilyInsert
  simp only [Pi.smul_apply,Measure.restrict_smul]
  refine Measure.ext fun E mE=>?_
  rw [Measure.sum_apply _ mE,Measure.smul_apply,Measure.sum_apply _ mE,ENNReal.smul_def,smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  let _ : IsFiniteMeasure (productBasePiece μ (η j) (C.cell i j)) := by
    unfold productBasePiece
    infer_instance
  rw [physicalFactorLift_smul (measurable_id.prodMap (F.measurable i j)),Measure.smul_apply,ENNReal.smul_def,smul_eq_mul]

omit [IsFiniteMeasure μ] [∀ i,IsProbabilityMeasure (ν i)] [∀ j,IsProbabilityMeasure (η j)] in
theorem typedFamilyRead_add (v w : ∀ j,Measure (Y×W j)) :
    typedFamilyRead C F (v+w)=typedFamilyRead C F v+typedFamilyRead C F w := by
  funext i
  unfold typedFamilyRead
  change (Measure.sum _) = Measure.sum _ + Measure.sum _
  rw [Measure.sum_add_sum]
  exact congrArg Measure.sum (funext fun j=>by simp [Measure.restrict_add,
    Measure.map_add _ _ (measurable_id.prodMap (F.measurable i j))])

omit [IsFiniteMeasure μ] [∀ i,IsProbabilityMeasure (ν i)] [∀ j,IsProbabilityMeasure (η j)] in
theorem typedFamilyRead_smul (a : ℝ≥0) (v : ∀ j,Measure (Y×W j)) :
    typedFamilyRead C F (a•v)=a•typedFamilyRead C F v := by
  funext i
  unfold typedFamilyRead
  have e (j : J) := Measure.map_smul (μ := (v j).restrict (Prod.fst⁻¹' C.cell i j)) (a:ENNReal)
    ((measurable_id.prodMap (F.measurable i j)).aemeasurable)
  refine Measure.ext fun E mE=>?_
  simp only [Pi.smul_apply,Measure.restrict_smul,e,Measure.sum_apply _ mE,Measure.smul_apply,
    ENNReal.smul_def,smul_eq_mul,ENNReal.tsum_mul_left]

omit [IsFiniteMeasure μ] [∀ i,IsProbabilityMeasure (ν i)] [∀ j,IsProbabilityMeasure (η j)] in
theorem typedUnusedMarginal_add (v w : ∀ j,Measure (Y×W j)) :
    typedUnusedMarginal C (v+w)=typedUnusedMarginal C v+typedUnusedMarginal C w := by
  unfold typedUnusedMarginal markedFamilyMarginal
  rw [Measure.sum_add_sum]
  exact congrArg Measure.sum (funext fun j=>by simp [Measure.restrict_add,Measure.map_add _ _ measurable_fst])

omit [IsFiniteMeasure μ] [∀ i,IsProbabilityMeasure (ν i)] [∀ j,IsProbabilityMeasure (η j)] in
theorem typedUnusedMarginal_smul (a : ℝ≥0) (v : ∀ j,Measure (Y×W j)) :
    typedUnusedMarginal C (a•v)=a•typedUnusedMarginal C v := by
  unfold typedUnusedMarginal markedFamilyMarginal
  refine Measure.ext fun E mE=>?_
  have e (j : J) := Measure.map_smul (μ := (v j).restrict (Prod.fst⁻¹' typedUnusedCells C j)) (a:ENNReal)
    (measurable_fst.aemeasurable)
  simp only [Pi.smul_apply,Measure.restrict_smul,e,Measure.sum_apply _ mE,
    Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.tsum_mul_left]

/-- Singularity is transported, including the case where two distinct
source summands share the same target summand over disjoint base cuts. -/
theorem typedFamilyInsert_singular (v w : ∀ i,Measure (Y×Z i))
    [∀ i,IsFiniteMeasure (v i)] [∀ i,IsFiniteMeasure (w i)]
    (hv : ∀ i,v i≪productBasePiece μ (ν i) (D i))
    (hw : ∀ i,w i≪productBasePiece μ (ν i) (D i))
    (h : ∀ i,(v i).MutuallySingular (w i)) (j : J) :
    (typedFamilyInsert C F v j).MutuallySingular (typedFamilyInsert C F w j) := by
  let B (i : I) : Set (Y×W j) := Prod.fst⁻¹' C.cell i j
  let ν₀ (i : I) := productBasePiece μ (η j) (C.cell i j)
  let r (i : I) := physicalFactorLift (Prod.map id (F.read i j)) (ν₀ i)
    ((v i).restrict (Prod.fst⁻¹' C.cell i j))
  let s (i : I) := physicalFactorLift (Prod.map id (F.read i j)) (ν₀ i)
    ((w i).restrict (Prod.fst⁻¹' C.cell i j))
  have ec (g : ∀ i,Measure (Y×Z i)) : typedFamilyInsert C F g j=
      Measure.sum (fun i=>(physicalFactorLift (Prod.map id (F.read i j)) (ν₀ i)
        ((g i).restrict (Prod.fst⁻¹' C.cell i j))).restrict (B i)) :=
    congrArg Measure.sum (funext fun i=>(typedFamilyInsert_piece_carried C F g i j).symm)
  rw [ec v,ec w]
  exact sum_restricted_pairs_singular B (fun i=>measurable_fst (C.meas i j))
    (fun _ _ h=>(C.col_disjoint j h).preimage _)
    ((C.col_countable j).mono (fun _ h=>by obtain ⟨x,hx⟩ := h; exact ⟨x.1,hx⟩))
    r s (fun i=>by
      let _ : IsFiniteMeasure (ν₀ i) := by
        unfold ν₀ productBasePiece
        infer_instance
      have hV : (v i).restrict (Prod.fst⁻¹' C.cell i j) ≪
          (ν₀ i).map (Prod.map id (F.read i j)) := by
        rw [show (ν₀ i).map (Prod.map id (F.read i j))=productBasePiece μ (ν i) (C.cell i j) from F.law i j]
        exact marked_restrict_ac (ν i) _ (hv i) subset_rfl (C.meas i j)
      have hW : (w i).restrict (Prod.fst⁻¹' C.cell i j) ≪
          (ν₀ i).map (Prod.map id (F.read i j)) := by
        rw [show (ν₀ i).map (Prod.map id (F.read i j))=productBasePiece μ (ν i) (C.cell i j) from F.law i j]
        exact marked_restrict_ac (ν i) _ (hw i) subset_rfl (C.meas i j)
      exact physicalFactorLift_singular (measurable_id.prodMap (F.measurable i j)) _ _ _ hV hW
        ((h i).mono Measure.restrict_le_self Measure.restrict_le_self))

#print axioms typedFamilyInsert_add
#print axioms typedFamilyInsert_singular
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
