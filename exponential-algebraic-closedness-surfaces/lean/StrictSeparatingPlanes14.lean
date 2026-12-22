module
public import StrictGenericSlices14
@[expose] public section
noncomputable section
open Set Cardinal Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {n q : ℕ}

/-- Descend the actual geometric dimension bound to one countable coefficient
field simultaneously at every point. Only finitely many coordinate
projections and their polynomial obstruction coefficients are required. -/
theorem field_of_dimension (Y : Set (Vec n)) (dim : ¬AtLeast Y id q) (D : Set ℂ) (count : D.Countable) :
    ∃ k : Subfield ℂ,Countable k ∧ D⊆k ∧
      ∀y∈Y,(AlgebraicIndependent.matroid k ℂ).cRk (range y)<(q:Cardinal) := by
  let I := Fin q ↪ Fin n
  have get (s : I) : ∃ P : MvPolynomial (Fin q) ℂ,P≠0∧∀y∈Y,eval (y ∘ s) P=0 := by
    have bad : ¬Dominant Y (fun y j=>y (s j)) := fun h=>dim ⟨s,h⟩
    unfold Dominant at bad
    push Not at bad
    obtain ⟨f,hf,z,v,ne⟩ := bad
    obtain ⟨P,p⟩ := as_polynomial hf
    refine ⟨P,fun h=>ne (by rw [p,h,map_zero]),fun y hy=>(p _).symm.trans (z _ hy)⟩
  choose P nz zeros using get
  let T := D ∪ ⋃i:I,((P i).coeffs : Set ℂ)
  have ct : T.Countable := count.union (Set.countable_iUnion fun i=>(P i).coeffs.finite_toSet.countable)
  let k := Subfield.closure T
  have ck : #k≤ℵ₀ := (Subfield.cardinalMk_closure_le_max T).trans
    (max_le (mk_le_aleph0_iff.mpr ct.to_subtype) le_rfl)
  refine ⟨k,mk_le_aleph0_iff.mp ck,fun x hx=>Subfield.subset_closure (Or.inl hx),?_⟩
  intro y hy
  by_contra! high
  let M := AlgebraicIndependent.matroid k ℂ
  obtain ⟨B,hB⟩ := M.exists_isBasis (range y) (by simp [M])
  rw [←hB.cardinalMk_eq_cRk,←mk_fin] at high
  obtain ⟨u⟩ := (Cardinal.le_def _ _).mp high
  choose j hj using fun i : Fin q=>(show ∃a,y a=(u i).val from hB.subset (u i).property)
  have ji : Function.Injective j := fun a b eq=>u.injective (Subtype.ext ((hj a).symm.trans (eq ▸ hj b)))
  let s : I := ⟨j,ji⟩
  have ind : AlgebraicIndependent k (y ∘ s) := by
    change AlgebraicIndependent k (fun i=>y (j i))
    simp_rw [hj]
    exact (show AlgebraicIndependent k ((↑):B→ℂ) from hB.indep).comp u u.injective
  have small : ((P s).coeffs : Set _) ⊆ range (algebraMap k ℂ) := by
    intro a ha
    exact ⟨⟨a,Subfield.subset_closure (Or.inr (mem_iUnion.mpr ⟨s,ha⟩))⟩,rfl⟩
  obtain ⟨Q,eq⟩ := mem_range_map_iff_coeffs_subset.mpr small
  have z : aeval (R:=k) (y ∘ s) Q=0 := by
    rw [aeval_def,eval₂_eq_eval_map,eq]; exact zeros _ _ hy
  have Q0 := (algebraicIndependent_iff.mp ind) Q z
  exact nz s (eq.symm.trans (Q0 ▸ map_zero _))

/-- The rank of normalized affine directions at a point with coefficients
in k is never greater than the rank of the original point. -/
theorem normalized_rank (k : Subfield ℂ) (a y : Vec n) (k0 : Fin n) (base : ∀j,a j∈k) :
    (AlgebraicIndependent.matroid k ℂ).cRk (range fun i=>(y i-a i)/(y k0-a k0)) ≤
      (AlgebraicIndependent.matroid k ℂ).cRk (range y) := by
  let M := AlgebraicIndependent.matroid k ℂ
  let A := Algebra.adjoin k (range y)
  let C := Subalgebra.algebraicClosure A ℂ
  have mem (i) : y i-a i ∈ C := C.algebraMap_mem
    (⟨y i-a i,A.sub_mem (Algebra.subset_adjoin (mem_range_self i)) (A.algebraMap_mem (⟨a i,base i⟩:k))⟩:A)
  apply (M.cRk_mono (b:=M.closure (range y)) _).trans (M.cRk_closure _).le
  rintro _ ⟨i,rfl⟩
  rw [AlgebraicIndependent.matroid_closure_eq]
  change (y i-a i)/(y k0-a k0)∈C
  rw [div_eq_mul_inv]
  exact C.mul_mem (mem i) ((show IsAlgebraic A (y k0-a k0) from mem k0).inv)

/-- Literal coordinate-projection dimension condition, no irreducibility or
smoothness assumption: q affine hyperplanes through a simultaneously avoid
every other point of any algebraic locus of dimension < q. -/
theorem separating_hyperplanes (Y : Set (Vec n)) (dim : ¬AtLeast Y id q) (a : Vec n) :
    ∃ c : Fin q × Fin n→ℂ,∀ y∈Y,(∀l,∑i,c (l,i)*(y i-a i)=0)→y=a := by
  obtain ⟨k,ck,base,rank⟩ := field_of_dimension Y dim (range a) (countable_range _)
  letI : Countable k := ck
  obtain ⟨c,ind⟩ := generic_coefficients k (Fin q × Fin n)
  refine ⟨c,?_⟩
  intro y hy ann
  by_contra ne
  obtain ⟨p,np⟩ : ∃p,y p-a p≠0 := by
    by_contra! h
    exact ne (funext fun i=>sub_eq_zero.mp (h i))
  cases n with
  | zero => exact Fin.elim0 p
  | succ n =>
    let t (i) := (y i-a i)/(y p-a p)
    have kill (l) : ∑i,c (l,i)*t i=0 := by
      simp_rw [t,mul_div_assoc']
      rw [← Finset.sum_div,ann,zero_div]
    exact (rank _ hy).not_ge ((no_generic_kernel k c ind t p (div_self np) kill).trans
      (normalized_rank k a y p fun i=>base (mem_range_self i)))

end EAC.ResultI.Return14
end
