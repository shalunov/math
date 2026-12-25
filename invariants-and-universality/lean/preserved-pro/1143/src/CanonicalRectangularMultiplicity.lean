module
public import LocalMultiplicityIntegrated

@[expose] public section

open Set Function MeasureTheory
open scoped ENNReal Cardinal
namespace InvariantsAndUniversality.MeasureGeometry.MarkedMatching

noncomputable section

variable {Y I J Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- A physical measurable pairing of two banks over the same base.
Each old and new coordinate needs only countably many nonempty cuts,
and the two sets of cuts exhaust the original coordinate a.e. -/
structure RectangularMarkedMatrix (μ : Measure Y) (A : I→Set Y) (B : J→Set Y) where
  cell : I→J→Set Y
  cell_measurable : ∀ i j,MeasurableSet (cell i j)
  cell_subset : ∀ i j,cell i j⊆A i∩B j
  row_disjoint : ∀ i,Pairwise (fun j k=>Disjoint (cell i j) (cell i k))
  col_disjoint : ∀ j,Pairwise (fun i k=>Disjoint (cell i j) (cell k j))
  row_countable : ∀ i,{j | (cell i j).Nonempty}.Countable
  col_countable : ∀ j,{i | (cell i j).Nonempty}.Countable
  row_full : ∀ i,μ (A i\⋃ j,cell i j)=0
  col_full : ∀ j,μ (B j\⋃ i,cell i j)=0

def RectangularMarkedMatrix.rev {μ : Measure Y} {A : I→Set Y} {B : J→Set Y}
    (D : RectangularMarkedMatrix μ A B) : RectangularMarkedMatrix μ B A where
  cell j i := D.cell i j
  cell_measurable j i := D.cell_measurable i j
  cell_subset j i := (D.cell_subset i j).trans (by rw [inter_comm])
  row_disjoint := D.col_disjoint
  col_disjoint := D.row_disjoint
  row_countable := D.col_countable
  col_countable := D.row_countable
  row_full := D.col_full
  col_full := D.row_full

variable (ν : Measure Z) [IsProbabilityMeasure ν]

theorem marked_row_sum_restrict_of_aE_cover {μ : Measure Y} {A : Set Y}
    (g : Measure (Y×Z)) (hg : g≪(μ.restrict A).prod ν)
    (D : J→Set Y) (mD : ∀ j,MeasurableSet (D j))
    (dD : Pairwise (fun j k=>Disjoint (D j) (D k)))
    (cD : {j | (D j).Nonempty}.Countable) (fD : μ (A\⋃ j,D j)=0) :
    Measure.sum (fun j=>g.restrict (Prod.fst ⁻¹' D j))=g := by
  apply sum_restrictions_of_countable_used (B:=fun j : J=>(Prod.fst : Y×Z→Y) ⁻¹' D j)
  · exact fun j=>measurable_fst (mD j)
  · exact fun _ _ h=>(dD h).preimage _
  · exact cD.mono (fun j (hj : ((Prod.fst : Y×Z→Y) ⁻¹' D j).Nonempty)=>by
      obtain ⟨x,hx⟩ := hj
      exact ⟨x.1,hx⟩)
  · let K := {j | (D j).Nonempty}
    have eq : (⋃ j,D j)=⋃ j : K,D j.1 := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨⟨j,x,hj⟩,hj⟩
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨j.1,hj⟩
    let _ : Countable K := cD.to_subtype
    have mU : MeasurableSet (⋃ j,D j) := by
      rw [eq]
      exact MeasurableSet.iUnion (fun j=>mD j.1)
    apply hg
    rw [← preimage_iUnion,← preimage_compl,← Measure.map_apply measurable_fst mU.compl,
      Measure.map_fst_prod,measure_univ,one_smul,Measure.restrict_apply mU.compl,inter_comm]
    exact fD

def RectangularMarkedMatrix.push {μ : Measure Y} {A : I→Set Y} {B : J→Set Y}
    (D : RectangularMarkedMatrix μ A B) (g : I→Measure (Y×Z)) (j : J) :
    Measure (Y×Z) :=
  Measure.sum (fun i=>(g i).restrict (Prod.fst⁻¹' D.cell i j))

theorem RectangularMarkedMatrix.push_AC {μ : Measure Y} [IsFiniteMeasure μ]
    {A : I→Set Y} {B : J→Set Y} (D : RectangularMarkedMatrix μ A B)
    (g : MatrixPositiveBand μ A ν) (j : J) :
    D.push (Z := Z) g.1 j≪(μ.restrict (B j)).prod ν :=
  Measure.absolutelyContinuous_sum_left (fun i=>marked_restrict_ac ν _ (g.2 i)
    ((D.cell_subset i j).trans inter_subset_right) (D.cell_measurable i j))

theorem RectangularMarkedMatrix.push_recover {μ : Measure Y}
    {A : I→Set Y} {B : J→Set Y} (D : RectangularMarkedMatrix μ A B)
    (g : MatrixPositiveBand μ A ν) :
    D.rev.push (D.push g.1)=g.1 := by
  funext i
  change Measure.sum (fun j=>(D.push g.1 j).restrict (Prod.fst⁻¹' D.cell i j))=g.1 i
  have e (j : J) : (D.push g.1 j).restrict (Prod.fst⁻¹' D.cell i j)=
      (g.1 i).restrict (Prod.fst⁻¹' D.cell i j) :=
    restr_sum_inter_unique (fun k : I=>(Prod.fst : Y×Z→Y)⁻¹' D.cell k j)
      (fun k=>measurable_fst (D.cell_measurable k j))
      (fun _ _ h=>(D.col_disjoint j h).preimage _) g.1 i
  simp only [e]
  exact marked_row_sum_restrict_of_aE_cover ν (g.1 i) (g.2 i)
    (D.cell i) (D.cell_measurable i) (D.row_disjoint i) (D.row_countable i) (D.row_full i)

theorem RectangularMarkedMatrix.push_mark {μ : Measure Y}
    {A : I→Set Y} {B : J→Set Y} (D : RectangularMarkedMatrix μ A B)
    (g : MatrixPositiveBand μ A ν) :
    Measure.sum (fun j=>(D.push g.1 j).map Prod.fst)=
      Measure.sum (fun i=>(g.1 i).map Prod.fst) := by
  simp only [RectangularMarkedMatrix.push,sum_map_marked_product_fst]
  rw [Measure.sum_comm]
  simp only [← sum_map_marked_product_fst]
  apply congrArg (Measure.map Prod.fst)
  apply congrArg Measure.sum
  funext i
  exact marked_row_sum_restrict_of_aE_cover ν (g.1 i) (g.2 i)
    (D.cell i) (D.cell_measurable i) (D.row_disjoint i) (D.row_countable i) (D.row_full i)

theorem RectangularMarkedMatrix.push_add {μ : Measure Y}
    {A : I→Set Y} {B : J→Set Y} (D : RectangularMarkedMatrix μ A B)
    (g h : I→Measure (Y×Z)) (j : J) :
    D.push (g+h) j=D.push g j+D.push h j := by
  simp only [RectangularMarkedMatrix.push,Pi.add_apply,Measure.restrict_add,Measure.sum_add_sum]

theorem RectangularMarkedMatrix.push_smul {μ : Measure Y}
    {A : I→Set Y} {B : J→Set Y} (D : RectangularMarkedMatrix μ A B)
    (c : ENNReal) (g : I→Measure (Y×Z)) (j : J) :
    D.push (c • g) j=c • D.push g j := by
  refine Measure.ext fun C mC=>?_
  simp only [RectangularMarkedMatrix.push,Pi.smul_apply,Measure.restrict_smul,
    Measure.sum_apply _ mC,Measure.smul_apply,smul_eq_mul,ENNReal.tsum_mul_left]

theorem RectangularMarkedMatrix.push_le {μ : Measure Y}
    {A : I→Set Y} {B : J→Set Y} (D : RectangularMarkedMatrix μ A B)
    {g h : I→Measure (Y×Z)} (hle : g≤h) :
    D.push g≤D.push h := by
  intro j
  apply Measure.le_iff.mpr
  intro C mC
  rw [RectangularMarkedMatrix.push,RectangularMarkedMatrix.push,Measure.sum_apply _ mC,Measure.sum_apply _ mC]
  exact ENNReal.tsum_le_tsum (fun i=>(Measure.restrict_mono_measure (hle i) _) C)

instance matrixPositiveBand_LE (μ : Measure Y) (A : I→Set Y) :
    LE (MatrixPositiveBand μ A ν) :=
  inferInstanceAs (LE {f : I→Measure (Y×Z) // ∀ i,f i≪(μ.restrict (A i)).prod ν})

def RectangularMarkedMatrix.positiveReindex {μ : Measure Y} [IsFiniteMeasure μ]
    {A : I→Set Y} {B : J→Set Y} (D : RectangularMarkedMatrix μ A B) :
    MatrixPositiveBand μ A ν≃o MatrixPositiveBand μ B ν where
  toEquiv := {
    toFun := fun g=>⟨D.push g.1,D.push_AC ν g⟩
    invFun := fun g=>⟨D.rev.push g.1,D.rev.push_AC ν g⟩
    left_inv := fun g=>Subtype.ext (D.push_recover ν g)
    right_inv := fun g=>Subtype.ext (D.rev.push_recover ν g) }
  map_rel_iff' := by
    intro g h
    change D.push g.1≤D.push h.1 ↔ g.1≤h.1
    exact ⟨fun hh=>by simpa only [D.push_recover ν] using D.rev.push_le hh,fun hh=>D.push_le hh⟩

#print axioms RectangularMarkedMatrix.positiveReindex
#print axioms RectangularMarkedMatrix.push_mark
section StableCanonicalRows
open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
universe u

abbrev CanonicalCardinalSlot := Σ c : Cardinal.{u},c.ord.ToType

def canonicalActiveSlot {J : Type u} {μ : Measure Y} {A : J→Set Y} {E : Set Y}
    (e : (patchCount μ A E).ord.ToType≃positiveSlots μ A E) :
    positiveSlots μ A E ↪ CanonicalCardinalSlot.{u} where
  toFun j := ⟨patchCount μ A E,e.symm j⟩
  inj' := fun _ _ h=>e.symm.injective (eq_of_heq (Sigma.mk.inj h).2)

theorem stable_slot_equiv {J : Type u} (μ : Measure Y) (A : J→Set Y) (E : Set Y) :
    Nonempty ((patchCount μ A E).ord.ToType≃positiveSlots μ A E) :=
  Cardinal.eq.mp (Cardinal.mk_ord_toType _)

set_option maxHeartbeats 2500000 in
/-- Combine all the independently stable count pieces, regrouping equal
cardinal values into their full strata. There is no pointwise AC across
an uncountable bank and no intersection of uncountably many null tests. -/
theorem canonical_full_rectangular_matrix {J : Type u} (μ : Measure Y) [IsFiniteMeasure μ]
    (A : J→Set Y) (mA : ∀ j,MeasurableSet (A j))
    (F : ℕ→Set Y) (mF : ∀ n,MeasurableSet (F n))
    (dj : Pairwise (Disjoint on F)) (co : μ (⋃ n,F n)ᶜ=0) (st : ∀ n,StableCount μ A (F n)) :
    Nonempty (RectangularMarkedMatrix μ
      (fun k : CanonicalCardinalSlot.{u}=>{x | slotField μ A F x=k.1}) A) := by
  classical
  let V (n : ℕ) := positiveSlots μ A (F n)
  let g (n : ℕ) := patchCount μ A (F n)
  let e (n : ℕ) := Classical.choice (stable_slot_equiv μ A (F n))
  let key (n : ℕ) : V n↪CanonicalCardinalSlot.{u} := canonicalActiveSlot (e n)
  let D (n : ℕ) := Classical.choice (stable_complete_marked_bank μ A mA (mF n) (st n))
  let U (i : CanonicalCardinalSlot.{u}) : Set Y := {x | slotField μ A F x=i.1}
  let C (n : ℕ) (i : CanonicalCardinalSlot.{u}) (j : J) : Set Y :=
    if hi : i∈range (key n) then
      if hj : j∈V n then (D n).cell (Classical.choose hi) ⟨j,hj⟩ else ∅ else ∅
  let R (i : CanonicalCardinalSlot.{u}) (j : J) : Set Y := ⋃ n,C n i j
  have ckey (n : ℕ) (i q : V n) :
      C n (key n i) q.1=(D n).cell i q := by
    have hi : key n i∈range (key n) := mem_range_self i
    simp only [C,dite_eq_left hi,dite_eq_left q.2]
    rw [show Classical.choose hi=i from (key n).injective (Classical.choose_spec hi)]
  have key_full (n : ℕ) (i : CanonicalCardinalSlot.{u}) (h : i.1=g n) :
      i∈range (key n) := by
    obtain ⟨k,t⟩ := i
    dsimp only at h
    subst k
    refine ⟨e n t,?_⟩
    change (Sigma.mk (g n) ((e n).symm (e n t)) : CanonicalCardinalSlot.{u})=Sigma.mk (g n) t
    rw [Equiv.symm_apply_apply]
  have ccover {n : ℕ} {i : CanonicalCardinalSlot.{u}} {j : J} {x : Y} (hx : x∈C n i j) :
      ∃ q l : V n,key n q=i ∧ l.1=j ∧ x∈(D n).cell q l := by
    by_cases hi : i∈range (key n)
    · by_cases hj : j∈V n
      · exact ⟨Classical.choose hi,⟨j,hj⟩,Classical.choose_spec hi,rfl,by
          simpa only [C,dite_eq_left hi,dite_eq_left hj] using hx⟩
      · simp only [C,dite_eq_left hi,dite_eq_right hj,mem_empty_iff_false] at hx
    · simp only [C,dite_eq_right hi,mem_empty_iff_false] at hx
  have ccontained {n : ℕ} {i : CanonicalCardinalSlot.{u}} {j : J} {x : Y} (hx : x∈C n i j) :
      x∈F n ∧ x∈U i ∧ x∈A j := by
    obtain ⟨q,l,hq,hl,hcl⟩ := ccover hx
    have hh := (D n).supported _ _ hcl
    refine ⟨hh.1,?_,hl ▸ hh.2⟩
    change slotField μ A F x=i.1
    rw [slotField_eq_of_mem μ A F dj hh.1,← hq]
    rfl
  have mc (n : ℕ) (i : CanonicalCardinalSlot.{u}) (j : J) : MeasurableSet (C n i j) := by
    by_cases hi : i∈range (key n)
    · by_cases hj : j∈V n
      · simpa only [C,dite_eq_left hi,dite_eq_left hj] using
          (D n).measurable_cell (Classical.choose hi) ⟨j,hj⟩
      · simp only [C,dite_eq_left hi,dite_eq_right hj]; exact MeasurableSet.empty
    · simp only [C,dite_eq_right hi]; exact MeasurableSet.empty
  have ca (n : ℕ) (i : CanonicalCardinalSlot.{u}) :
      {j : J | (C n i j).Nonempty}.Countable := by
    by_cases hi : i∈range (key n)
    · refine (((D n).row_support (Classical.choose hi)).image Subtype.val).mono ?_
      rintro j ⟨x,hx⟩
      obtain ⟨q,l,hq,hl,h⟩ := ccover hx
      have eq : q=Classical.choose hi := (key n).injective (hq.trans (Classical.choose_spec hi).symm)
      exact ⟨l,⟨x,eq ▸ h⟩,hl⟩
    · apply Set.countable_empty.mono
      intro j hj
      obtain ⟨x,hx⟩ := hj
      exact False.elim (hi ((ccover hx).choose_spec.choose_spec.1 ▸ mem_range_self _))
  have cb (n : ℕ) (j : J) :
      {i : CanonicalCardinalSlot.{u} | (C n i j).Nonempty}.Countable := by
    by_cases hj : j∈V n
    · refine (((D n).column_support ⟨j,hj⟩).image (key n)).mono ?_
      rintro i ⟨x,hx⟩
      obtain ⟨q,l,hq,hl,h⟩ := ccover hx
      have eq : l=⟨j,hj⟩ := Subtype.ext hl
      exact ⟨q,⟨x,eq ▸ h⟩,hq⟩
    · apply Set.countable_empty.mono
      intro i hi
      obtain ⟨x,hx⟩ := hi
      obtain ⟨_,l,_,hl,_⟩ := ccover hx
      exact False.elim (hj (hl ▸ l.2))
  have same (n m : ℕ) {i i' : CanonicalCardinalSlot.{u}} {j j' : J} {x : Y}
      (hx : x∈C n i j) (hx' : x∈C m i' j') : n=m := by
    by_contra h
    exact disjoint_left.mp (dj h) (ccontained hx).1 (ccontained hx').1
  have rowDis (i : CanonicalCardinalSlot.{u}) : Pairwise (fun j k=>Disjoint (R i j) (R i k)) := by
    intro j l hj
    apply disjoint_left.mpr
    intro x hx hxl
    obtain ⟨n,hx⟩ := mem_iUnion.mp hx
    obtain ⟨m,hxl⟩ := mem_iUnion.mp hxl
    have eq := same n m hx hxl
    subst m
    obtain ⟨a,j',ha,hj',h⟩ := ccover hx
    obtain ⟨b,l',hb,hl',hl⟩ := ccover hxl
    have eqq : b=a := (key n).injective (hb.trans ha.symm)
    subst b
    exact disjoint_left.mp ((D n).row_disjoint a (fun h=>hj (hj'.symm.trans
      ((congrArg Subtype.val h).trans hl')))) h hl
  have colDis (j : J) : Pairwise (fun i k=>Disjoint (R i j) (R k j)) := by
    intro i k hi
    apply disjoint_left.mpr
    intro x hx hxk
    obtain ⟨n,hx⟩ := mem_iUnion.mp hx
    obtain ⟨m,hxk⟩ := mem_iUnion.mp hxk
    have eq := same n m hx hxk
    subst m
    obtain ⟨a,j',ha,hj',h⟩ := ccover hx
    obtain ⟨b,l',hb,hl',hl⟩ := ccover hxk
    have eqq : l'=j' := Subtype.ext (hl'.trans hj'.symm)
    subst l'
    exact disjoint_left.mp ((D n).column_disjoint j' (fun h=>hi
      (ha.symm.trans ((congrArg (key n) h).trans hb)))) h hl
  have nrow (n : ℕ) (i : CanonicalCardinalSlot.{u}) :
      μ ((U i∩F n)\⋃ j,R i j)=0 := by
    by_cases eq : i.1=g n
    · obtain ⟨q,hq⟩ := key_full n i eq
      apply measure_mono_null _ ((D n).row_full q)
      intro x hx
      refine ⟨hx.1.2,?_⟩
      intro hy
      obtain ⟨l,hl⟩ := mem_iUnion.mp hy
      apply hx.2
      refine mem_iUnion.mpr ⟨l.1,mem_iUnion.mpr ⟨n,?_⟩⟩
      rwa [← hq,ckey]
    · apply measure_mono_null _ (measure_empty (μ := μ))
      intro x hx
      exact False.elim (eq (hx.1.1.symm.trans (slotField_eq_of_mem μ A F dj hx.1.2)))
  have ncol (n : ℕ) (j : J) :
      μ ((A j∩F n)\⋃ i,R i j)=0 := by
    by_cases hj : j∈V n
    · have hjn := (D n).column_full ⟨j,hj⟩
      have inc : (A j∩F n)\⋃ i,R i j⊆∅ := by
        intro x hx
        exfalso
        apply hx.2
        have h : x∈⋃ i,(D n).cell i ⟨j,hj⟩ := hjn.symm ▸ ⟨hx.1.2,hx.1.1⟩
        obtain ⟨q,hq⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨key n q,mem_iUnion.mpr ⟨n,by rwa [ckey n q ⟨j,hj⟩]⟩⟩
      exact measure_mono_null inc measure_empty
    · apply measure_mono_null sdiff_subset
      rw [inter_comm]
      exact not_not.mp hj
  have whole {W : Set Y} {G : Set Y} (h : ∀ n,μ ((W∩F n)\G)=0) : μ (W\G)=0 := by
    apply measure_mono_null (t:=(⋃ n,F n)ᶜ∪⋃ n,(W∩F n)\G) ?_
      (measure_union_null co (measure_iUnion_null h))
    intro x hx
    by_cases hz : x∈⋃ n,F n
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact mem_union_right _ (mem_iUnion.mpr ⟨n,⟨hx.1,hn⟩,hx.2⟩)
    · exact mem_union_left _ hz
  refine ⟨⟨R,fun i j=>MeasurableSet.iUnion fun n=>mc n i j,?_,rowDis,colDis,?_,?_,
    fun i=>whole (fun n=>nrow n i),fun j=>whole (fun n=>ncol n j)⟩⟩
  · intro i j x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact (ccontained hn).2
  · intro i
    refine (countable_iUnion (fun n=>ca n i)).mono ?_
    rintro j ⟨x,hx⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n,x,hn⟩
  · intro j
    refine (countable_iUnion (fun n=>cb n j)).mono ?_
    rintro i ⟨x,hx⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n,x,hn⟩

#print axioms canonical_full_rectangular_matrix
end StableCanonicalRows

end
end InvariantsAndUniversality.MeasureGeometry.MarkedMatching
