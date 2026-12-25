module
public import CanonicalRectangularMultiplicity
public import MarkedSignedCoordinateL1

@[expose] public section

open Set Function MeasureTheory
open scoped ENNReal NNReal Cardinal
namespace InvariantsAndUniversality.MeasureGeometry.MarkedMatching
noncomputable section
variable {Y T : Type*} [MeasurableSpace Y]
variable {I J : T→Type*} {Z : T→Type*} [∀ t,MeasurableSpace (Z t)]

theorem measure_sum_sigma_by_eval {H : T→Type*} {X : Type*} [MeasurableSpace X]
    (m : (Σ t,H t)→Measure X) :
    Measure.sum m=Measure.sum (fun t=>Measure.sum (fun i : H t=>m ⟨t,i⟩)) := by
  refine Measure.ext fun E mE=>?_
  simp only [Measure.sum_apply _ mE]
  exact ENNReal.tsum_sigma' _

def blockMatrixReference (μ : Measure Y) (A : ∀ t,I t→Set Y) (ν : ∀ t,Measure (Z t))
    (i : Σ t,I t) : Measure (Y×Z i.1) :=
  (μ.restrict (A i.1 i.2)).prod (ν i.1)

theorem coordinate_sum_mass_eq_mark_total
    (x : ∀ i : Σ t,I t,Measure (Y×Z i.1)) :
    (∑' i,x i univ)=(Measure.sum (fun i=>(x i).map Prod.fst)) univ := by
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]

structure MarkedCoordinateReindex
    {I₀ J₀ : Type*} {V : I₀→Type*} {W : J₀→Type*}
    [∀ i,MeasurableSpace (V i)] [∀ j,MeasurableSpace (W j)]
    (m : ∀ i,Measure (V i)) (n : ∀ j,Measure (W j))
    (p : ∀ i,V i→Y) (q : ∀ j,W j→Y) where
  equiv : CoordinatePositiveL1 m ≃ CoordinatePositiveL1 n
  add : ∀ u v w : CoordinatePositiveL1 m,w.1=u.1+v.1→(equiv w).1=(equiv u).1+(equiv v).1
  smul : ∀ (c : ℝ≥0) (u w : CoordinatePositiveL1 m),w.1=c • u.1→(equiv w).1=c • (equiv u).1
  mark : ∀ u,Measure.sum (fun j=>((equiv u).1 j).map (q j))=Measure.sum (fun i=>(u.1 i).map (p i))
  singular : ∀ u v,(∀ i,(u.1 i).MutuallySingular (v.1 i))↔
    ∀ j,((equiv u).1 j).MutuallySingular ((equiv v).1 j)

-- Use the shorter general API with no unused measurable-space parameters.

set_option maxHeartbeats 1700000 in
theorem block_rectangular_marked_reindex (μ : Measure Y) [IsFiniteMeasure μ]
    (A : ∀ t,I t→Set Y) (B : ∀ t,J t→Set Y) (ν : ∀ t,Measure (Z t))
    [∀ t,IsProbabilityMeasure (ν t)] (D : ∀ t,RectangularMarkedMatrix μ (A t) (B t)) :
    Nonempty (MarkedCoordinateReindex (blockMatrixReference μ A ν) (blockMatrixReference μ B ν)
      (fun _=>Prod.fst) (fun _=>Prod.fst)) := by
  let U := CoordinatePositiveL1 (blockMatrixReference μ A ν)
  let V := CoordinatePositiveL1 (blockMatrixReference μ B ν)
  let rowU (u : U) (t : T) : MatrixPositiveBand μ (A t) (ν t) :=
    ⟨fun i=>u.1 ⟨t,i⟩,fun i=>u.2.1 ⟨t,i⟩⟩
  let rowV (v : V) (t : T) : MatrixPositiveBand μ (B t) (ν t) :=
    ⟨fun j=>v.1 ⟨t,j⟩,fun j=>v.2.1 ⟨t,j⟩⟩
  let push (u : U) (j : Σ t,J t) := (D j.1).push (rowU u j.1).1 j.2
  let pull (v : V) (i : Σ t,I t) := (D i.1).rev.push (rowV v i.1).1 i.2
  have mark (u : U) : Measure.sum (fun j=>(push u j).map Prod.fst)=
      Measure.sum (fun i=>(u.1 i).map Prod.fst) := by
    simp only [measure_sum_sigma_by_eval]
    apply congrArg Measure.sum
    funext t
    exact (D t).push_mark (ν t) (rowU u t)
  have revMark (v : V) : Measure.sum (fun i=>(pull v i).map Prod.fst)=
      Measure.sum (fun j=>(v.1 j).map Prod.fst) := by
    simp only [measure_sum_sigma_by_eval]
    apply congrArg Measure.sum
    funext t
    exact (D t).rev.push_mark (ν t) (rowV v t)
  let F (u : U) : V := ⟨push u,fun j=>(D j.1).push_AC (ν j.1) (rowU u j.1) j.2,
    by rw [coordinate_sum_mass_eq_mark_total (Y := Y),mark,← coordinate_sum_mass_eq_mark_total (Y := Y)]
       exact u.2.2⟩
  let G (v : V) : U := ⟨pull v,fun i=>(D i.1).rev.push_AC (ν i.1) (rowV v i.1) i.2,
    by rw [coordinate_sum_mass_eq_mark_total (Y := Y),revMark,← coordinate_sum_mass_eq_mark_total (Y := Y)]
       exact v.2.2⟩
  have left (u : U) : G (F u)=u := by
    apply Subtype.ext
    funext i
    exact congrFun ((D i.1).push_recover (ν i.1) (rowU u i.1)) i.2
  have right (v : V) : F (G v)=v := by
    apply Subtype.ext
    funext j
    exact congrFun ((D j.1).rev.push_recover (ν j.1) (rowV v j.1)) j.2
  let e : U≃V := ⟨F,G,left,right⟩
  have hsPush {u v : U} (h : ∀ i,(u.1 i).MutuallySingular (v.1 i)) (j : Σ t,J t) :
      ((F u).1 j).MutuallySingular ((F v).1 j) := by
    change ((D j.1).push (rowU u j.1).1 j.2).MutuallySingular ((D j.1).push (rowU v j.1).1 j.2)
    exact sum_restricted_pairs_singular (fun i=>Prod.fst⁻¹'(D j.1).cell i j.2)
      (fun i=>measurable_fst ((D j.1).cell_measurable i j.2))
      (fun _ _ h=>(D j.1).col_disjoint j.2 h |>.preimage _)
      (((D j.1).col_countable j.2).mono fun _ h=>by obtain ⟨x,hx⟩ := h; exact ⟨x.1,hx⟩)
      (rowU u j.1).1 (rowU v j.1).1 (fun i=>h ⟨j.1,i⟩)
  have hsPull {u v : V} (h : ∀ i,(u.1 i).MutuallySingular (v.1 i)) (j : Σ t,I t) :
      ((G u).1 j).MutuallySingular ((G v).1 j) := by
    change ((D j.1).rev.push (rowV u j.1).1 j.2).MutuallySingular ((D j.1).rev.push (rowV v j.1).1 j.2)
    exact sum_restricted_pairs_singular (fun i=>Prod.fst⁻¹'(D j.1).cell j.2 i)
      (fun i=>measurable_fst ((D j.1).cell_measurable j.2 i))
      (fun _ _ h=>(D j.1).row_disjoint j.2 h |>.preimage _)
      (((D j.1).row_countable j.2).mono fun _ h=>by obtain ⟨x,hx⟩ := h; exact ⟨x.1,hx⟩)
      (rowV u j.1).1 (rowV v j.1).1 (fun i=>h ⟨j.1,i⟩)
  refine ⟨⟨e,?_,?_,mark,?_⟩⟩
  · intro u v w h
    funext j
    change (D j.1).push (rowU w j.1).1 j.2=
      (D j.1).push (rowU u j.1).1 j.2+(D j.1).push (rowU v j.1).1 j.2
    rw [show (rowU w j.1).1=(rowU u j.1).1+(rowU v j.1).1 from
          funext fun i=>congrFun h ⟨j.1,i⟩,RectangularMarkedMatrix.push_add]
  · intro c u w h
    funext j
    change (D j.1).push (rowU w j.1).1 j.2=c • (D j.1).push (rowU u j.1).1 j.2
    rw [show (rowU w j.1).1=c • (rowU u j.1).1 from funext fun i=>congrFun h ⟨j.1,i⟩]
    exact (D j.1).push_smul (c:ENNReal) (rowU u j.1).1 j.2
  · intro u v
    refine ⟨fun h j=>hsPush h j,fun h j=>?_⟩
    change ∀ k,((F u).1 k).MutuallySingular ((F v).1 k) at h
    simpa only [left] using hsPull h j

def MarkedCoordinateReindex.after {S K I₀ J₀ : Type*} [MeasurableSpace S]
    {V : I₀→Type*} {W : J₀→Type*} [∀ i,MeasurableSpace (V i)] [∀ j,MeasurableSpace (W j)]
    {r : K→Measure S} {m : ∀ i,Measure (V i)} {n : ∀ j,Measure (W j)}
    {p : S→Y} {q : ∀ i,V i→Y} {h : ∀ j,W j→Y}
    (C : MarkedCoordinateReindex m n q h) (L : MarkedPositiveCoordinates r m p q)
    (mh : ∀ j,Measurable (h j)) : MarkedPositiveCoordinates r n p h where
  equiv := L.equiv.trans C.equiv
  source_measurable := L.source_measurable
  target_measurable := mh
  add u v := C.add (L.equiv u) (L.equiv v) (L.equiv (u.add v)) (L.add u v)
  smul c u := C.smul c (L.equiv u) (L.equiv (u.smul c)) (L.smul c u)
  marked u := (C.mark (L.equiv u)).trans (L.marked u)
  disjoint u v := (L.disjoint u v).trans (C.singular (L.equiv u) (L.equiv v))

#print axioms block_rectangular_marked_reindex
#print axioms MarkedCoordinateReindex.after
end
end InvariantsAndUniversality.MeasureGeometry.MarkedMatching
