module
public import StrictSeparatingPlanes14
public import StrictInitial14
@[expose] public section
noncomputable section
open Set Cardinal Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {n q : ℕ}

theorem dim_union {A B : Set (Vec n)} (ha : ¬AtLeast A id q) (hb : ¬AtLeast B id q) :
    ¬AtLeast (A∪B) id q := by
  rintro ⟨s,dom⟩
  exact (StrictInitial.dominant_union _ dom).elim (fun h=>ha ⟨s,h⟩) (fun h=>hb ⟨s,h⟩)

theorem dim_iUnion {ι : Type} [Fintype ι] (Y : ι→Set (Vec n)) (dim : ∀i,¬AtLeast (Y i) id q) :
    ¬AtLeast (⋃i,Y i) id q := by
  have finite (I : Finset ι) : ¬AtLeast (⋃i∈I,Y i) id q := by
    induction I using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      rintro ⟨s,h⟩
      exact one_ne_zero (h _ (Poly.c 1) (by simp) 0)
    | insert i I hi ih =>
      rw [Finset.set_biUnion_insert]
      exact dim_union (dim _) ih
  simpa using finite Finset.univ

def direction (a : Vec n) (y : Vec (n+1)) : Vec n := fun i=>y i.succ-a i*y 0
def normalizedChart (Y : Set (Vec (n+1))) (p : Fin (n+1)) : Set (Vec (n+1)) :=
  {z | ∃y∈Y,y p≠0∧z=fun i=>y i/y p}

theorem direction_rank (k : Subfield ℂ) (a : Vec n) (z : Vec (n+1)) (p : Fin n)
    (base : ∀j,a j∈k) : (AlgebraicIndependent.matroid k ℂ).cRk
      (range fun i=>direction a z i / direction a z p) ≤ (AlgebraicIndependent.matroid k ℂ).cRk (range z) := by
  let M := AlgebraicIndependent.matroid k ℂ
  let A := Algebra.adjoin k (range z)
  let C := Subalgebra.algebraicClosure A ℂ
  have m (i) : z i ∈ A := Algebra.subset_adjoin (mem_range_self i)
  have θ (i) : direction a z i ∈ C := C.algebraMap_mem
    (⟨_,A.sub_mem (m _) (A.mul_mem (A.algebraMap_mem (⟨a i,base i⟩:k)) (m _))⟩:A)
  apply (M.cRk_mono (b:=M.closure (range z)) _).trans (M.cRk_closure _).le
  rintro _ ⟨i,rfl⟩
  rw [AlgebraicIndependent.matroid_closure_eq]
  change direction a z i / direction a z p∈C
  rw [div_eq_mul_inv]
  exact C.mul_mem (θ i) ((show IsAlgebraic A (direction a z p) from θ p).inv)

/-- Genuine projective separation. The SAME q hyperplanes through [1:a]
miss all other rays in Y, including points at infinity, provided each of
the finitely many ordinary projective charts has dimension <q. -/
theorem projective_separators (Y : Set (Vec (n+1))) (dim : ∀p,¬AtLeast (normalizedChart Y p) id q)
    (a : Vec n) : ∃c : Fin q × Fin n→ℂ,∀y∈Y,
    (∀l,∑i,c (l,i)*direction a y i=0) → y=y 0 • Fin.cons 1 a := by
  let U := ⋃j,normalizedChart Y j
  obtain ⟨k,ck,base,rank⟩ := field_of_dimension U (dim_iUnion _ dim) (range a) (countable_range _)
  letI : Countable k := ck
  obtain ⟨c,ind⟩ := generic_coefficients k (Fin q × Fin n)
  refine ⟨c,?_⟩
  intro y hy ann
  suffices wz : ∀i,direction a y i=0 by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa [mul_comm] using sub_eq_zero.mp (wz i)
  by_contra! ne
  obtain ⟨p,np⟩:=ne
  obtain ⟨j,nj⟩ : ∃j,y j≠0 := by
    by_contra! h
    apply np
    simp [direction,h]
  let z (i) := y i/y j
  have hz : z∈U := mem_iUnion.mpr ⟨j,y,hy,nj,rfl⟩
  have eq (i) : direction a z i=direction a y i/y j := by dsimp [direction,z]; ring
  have zp : direction a z p≠0 := eq p ▸ div_ne_zero np nj
  cases n with
  | zero => exact Fin.elim0 p
  | succ n =>
    let t (i) := direction a z i / direction a z p
    have ann' (l) : ∑i,c (l,i)*t i=0 := by
      simp_rw [t,mul_div_assoc']
      rw [←Finset.sum_div]
      simp_rw [eq,mul_div_assoc']
      rw [←Finset.sum_div,ann,zero_div,zero_div]
    exact (rank z hz).not_ge ((no_generic_kernel k c ind t p (div_self zp) ann').trans
      (direction_rank k a z p fun i=>base (mem_range_self i)))
end EAC.ResultI.Return14
end
