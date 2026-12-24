module
public import TypedPhysicalLinearity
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
variable (C : TypedCutMatrix μ D A Q) {ν : ∀ i,Measure (Z i)} {η : ∀ j,Measure (W j)}
variable [∀ i,IsProbabilityMeasure (ν i)] [∀ j,IsProbabilityMeasure (η j)]
variable (F : TypedPhysicalFactors C ν η)

theorem physicalFactorLift_equiv_right {V U : Type*} [MeasurableSpace V] [MeasurableSpace U]
    (e : V ≃ᵐ U) (ρ v : Measure V) [IsFiniteMeasure ρ] [IsFiniteMeasure v] (h : v≪ρ) :
    physicalFactorLift e ρ (v.map e)=v := by
  have hp := physicalFactorLift_readback e.measurable ρ (v.map e) (h.map e.measurable)
  have he := congrArg (Measure.map e.symm) hp
  rw [Measure.map_map e.symm.measurable e.measurable,Measure.map_map e.symm.measurable e.measurable,
    show (e.symm : U→V)∘e=id from funext e.symm_apply_apply,Measure.map_id,Measure.map_id] at he
  exact he

omit [∀ i,IsProbabilityMeasure (ν i)] in
/-- With equal-type fibre isomorphisms, the reverse-forward product is
exactly restriction to the used cuts, with no conditional-density loss. -/
theorem typedFamilyInsert_read_exact_used (v : ∀ j,Measure (Y×W j)) [∀ j,IsFiniteMeasure (v j)]
    (hv : ∀ j,v j≪productBasePiece μ (η j) (A j))
    (iso : ∀ i j,(C.cell i j).Nonempty→∃ e : W j≃ᵐZ i,(e : W j→Z i)=F.read i j) :
    ∀ j,typedFamilyInsert C F (typedFamilyRead C F v) j=
      (v j).restrict (Prod.fst⁻¹' ⋃ i,C.cell i j) := by
  classical
  intro j
  have piece (i : I) :
      physicalFactorLift (Prod.map id (F.read i j)) (productBasePiece μ (η j) (C.cell i j))
        ((typedFamilyRead C F v i).restrict (Prod.fst⁻¹' C.cell i j)) =
      (v j).restrict (Prod.fst⁻¹' C.cell i j) := by
    let d (k : J) : Set (Y×Z i) := Prod.fst⁻¹' C.cell i k
    let u (k : J) := ((v k).restrict (Prod.fst⁻¹' C.cell i k)).map (Prod.map id (F.read i k))
    have support (k : J) : (u k).restrict (d k)=u k := by
      unfold u d
      rw [Measure.restrict_map (measurable_id.prodMap (F.measurable i k))
        (measurable_fst (C.meas i k))]
      have e : (Prod.map id (F.read i k)) ⁻¹' d k=Prod.fst⁻¹' C.cell i k := rfl
      rw [e,Measure.restrict_restrict (measurable_fst (C.meas i k)),inter_self]
    have eq : (typedFamilyRead C F v i).restrict (d j)=u j := calc
      _ = (Measure.sum fun k=>(u k).restrict (d k)).restrict (d j) := by
        unfold typedFamilyRead
        simp only [support,u]
      _=(u j).restrict (d j) := restr_sum_inter_unique d (fun k=>measurable_fst (C.meas i k))
        (fun _ _ h=>(C.row_disjoint i h).preimage _) u j
      _=u j := support j
    rw [eq]
    by_cases h : (C.cell i j).Nonempty
    · obtain ⟨e,he⟩ := iso i j h
      let E : Y×W j≃ᵐY×Z i := (MeasurableEquiv.refl Y).prodCongr e
      have ef : (E : Y×W j→Y×Z i)=Prod.map id (F.read i j) := by
        rw [← he]
        rfl
      change physicalFactorLift (Prod.map id (F.read i j))
        (productBasePiece μ (η j) (C.cell i j))
        (((v j).restrict (Prod.fst⁻¹' C.cell i j)).map (Prod.map id (F.read i j)))=_
      rw [← ef]
      let _ : IsFiniteMeasure (productBasePiece μ (η j) (C.cell i j)) := by
        unfold productBasePiece
        infer_instance
      exact physicalFactorLift_equiv_right E _ _
        (marked_restrict_ac (η j) _ (hv j) subset_rfl (C.meas i j))
    · have he := not_nonempty_iff_eq_empty.mp h
      simp [he,u,productBasePiece,physicalFactorLift]
  unfold typedFamilyInsert
  simp only [piece]
  apply Measure.add_left_inj ((v j).restrict (Prod.fst⁻¹' typedUnusedCells C j)) _ _ |>.mp
  rw [typed_used_plus_unused_single C v j]
  exact (Measure.restrict_add_restrict_compl (measurable_fst (typedUsedCells_measurable C j))).symm

omit [∀ i,IsProbabilityMeasure (ν i)] in
theorem typedFamilyInsert_singular_unused (v : ∀ i,Measure (Y×Z i)) (w : ∀ j,Measure (Y×W j))
    (j : J) : ((w j).restrict (Prod.fst⁻¹' typedUnusedCells C j)).MutuallySingular
      (typedFamilyInsert C F v j) := by
  let U : Set (Y×W j) := Prod.fst⁻¹' (⋃ i,C.cell i j)
  have mU : MeasurableSet U := measurable_fst (typedUsedCells_measurable C j)
  refine ⟨U,mU,?_,?_⟩
  · rw [Measure.restrict_apply mU]
    have ee : U ∩ (Prod.fst : Y×W j→Y) ⁻¹' typedUnusedCells C j=∅ := by
      change U∩Uᶜ=∅
      exact inter_compl_self U
    rw [ee,measure_empty]
  · unfold typedFamilyInsert
    rw [Measure.sum_apply _ mU.compl]
    apply ENNReal.tsum_eq_zero.2
    intro i
    let L := physicalFactorLift (Prod.map id (F.read i j))
      (productBasePiece μ (η j) (C.cell i j)) ((v i).restrict (Prod.fst⁻¹' C.cell i j))
    have le : L Uᶜ = 0 := by
      have he : L.restrict (Prod.fst⁻¹' C.cell i j)=L := typedFamilyInsert_piece_carried C F v i j
      rw [← he,Measure.restrict_apply mU.compl]
      apply measure_mono_null (t:=∅) _ measure_empty
      intro x hx
      exact False.elim (hx.1 (mem_iUnion.mpr ⟨i,hx.2⟩))
    exact le

#print axioms typedFamilyInsert_read_exact_used
#print axioms typedFamilyInsert_singular_unused
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
