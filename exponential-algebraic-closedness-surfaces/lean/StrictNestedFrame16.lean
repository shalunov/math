module
public import StrictBlockSplit16
public import WeightedPoleChange15
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

variable {Z:Type} [AddCommGroup Z] [Module.IsTorsionFree ℤ Z]
def stack (η:(Fin m⊕Fin r)≃Fin n)(A:Rows m n)(C:Rows r n):Rows n n:=fun i=>Sum.elim A C (η.symm i)
theorem picked (η:(Fin m⊕Fin r)≃Fin n)(A:Rows m n)(C:Rows r n):
  selectRows (leftPick η)*stack η A C=A ∧ selectRows (rightPick η)*stack η A C=C:=by
  constructor
  · funext i;rw [select_mul];change Sum.elim A C (η.symm (η (.inl i)))=A i;rw [Equiv.symm_apply_apply];rfl
  · funext i;rw [select_mul];change Sum.elim A C (η.symm (η (.inr i)))=C i;rw [Equiv.symm_apply_apply];rfl
theorem row_stack (η:(Fin m⊕Fin r)≃Fin n)(A:Rows m n)(C:Rows r n)(v:Row n):
    v ᵥ* stack η A C=(v ∘ leftPick η) ᵥ* A+(v ∘ rightPick η) ᵥ* C:=by
  funext j;change (∑l,v l*stack η A C l j)=_+_
  rw [←η.sum_comp (fun l=>v l*stack η A C l j),Fintype.sum_sum_type]
  simp only [stack,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr];rfl

/-- Simultaneously retain each prescribed saturated defective row as one
coordinate and adapt the remaining coordinates to the entire growth kernel. -/
theorem nested_frame (B:Rows m n)(bs:Sat B)(G:Row n→ₗ[ℤ] Z)(incl:∀i,G (B i)=0):
    ∃ (U H:Rows n n)(slow:Set (Fin n))(b:Fin m↪Fin n),
      U*H=1 ∧ H*U=1 ∧ selectRows b*U=B ∧ range b⊆slow ∧
      ∀v:Row n,G (v ᵥ* U)=0 ↔ Supported slow v:=by
  classical
  obtain ⟨r,dims,B',D,C,split⟩:=complement bs
  let η:(Fin m⊕Fin r)≃Fin n:=finSumFinEquiv.trans (finCongr dims)
  let b:=leftPick η;let c:=rightPick η
  let F:=G.comp C.vecMulLinear
  obtain ⟨T,S,test⟩:=integer_adapted_basis F
  let A:=basisRows T
  obtain ⟨J,ri,li⟩:=row_basis_matrix T
  let U:=stack η B (A*C)
  let H:=B'*selectRows b+(D*J)*selectRows c
  let slow:=range b ∪ c '' S
  have pair:=picked η B (A*C)
  have bu:selectRows b*U=B:=pair.1
  have cu:selectRows c*U=A*C:=pair.2
  have hu:H*U=1:=by
    change (B'*selectRows b+(D*J)*selectRows c)*U=_
    rw [Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,bu,cu,Matrix.mul_assoc,←Matrix.mul_assoc J,li,Matrix.one_mul,split]
  refine ⟨U,H,slow,b,mul_eq_one_comm.mp hu,hu,bu,subset_union_left,?_⟩
  intro v
  have a0:G ((v ∘ b) ᵥ* B)=0:=by
    rw [Matrix.vecMul_eq_sum,map_sum];apply Finset.sum_eq_zero;intro j _;rw [map_smul,incl,smul_zero]
  have eq:G (v ᵥ* U)=F ((v ∘ c) ᵥ* A):=by
    rw [row_stack,map_add,a0,zero_add];change G ((v∘c) ᵥ* (A*C))=G (((v∘c) ᵥ* A) ᵥ* C);rw [Matrix.vecMul_vecMul]
  rw [eq,test];change (∀j∉S,T.repr ((v∘c) ᵥ* basisRows T) j=0) ↔ Supported slow v
  simp only [basis_row_coeff]
  constructor
  · intro h j out;obtain ⟨i,rfl⟩:=η.surjective j;cases i with
    | inl i=>exact (out (Or.inl ⟨i,rfl⟩)).elim
    | inr i=>exact h i (fun hin=>out (Or.inr ⟨i,hin,rfl⟩))
  · intro h j out;apply h
    rintro (⟨i,hi⟩|⟨i,hi,e⟩)
    · exact Sum.inl_ne_inr (η.injective hi)
    · exact out (c.injective e ▸ hi)
end EAC.ResultI.Weighted15.Block16
end
