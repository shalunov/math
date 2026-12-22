module
public import SlabCodimension14
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

open Count.HP.Path.Relative.Slab
theorem ideal_basis {A : Type} [AddCommGroup A] (I:Ideal (AddMonoidAlgebra K A)) (S:Finset A) :
    ∃ (h:ℕ) (H:Fin h→AddMonoidAlgebra K A),
      h+Module.finrank K (boxSpace I S)=S.card ∧ LinearIndependent K H ∧
      ∀i,H i∈I ∧ (H i).coeff.support⊆S := by
  classical
  let v:=fun i:S=>(single i.val (1:K):AddMonoidAlgebra K A)
  let T:=Fintype.linearCombination K v
  let q:=Ideal.Quotient.mkₐ K I
  let U:=q.toLinearMap.comp T
  have tv:LinearIndependent K v:=(basis A K).linearIndependent.comp _ Subtype.val_injective
  have ru:LinearMap.range U=boxSpace I S:=by
    have eq:U=Fintype.linearCombination K (q ∘ v):=by
      ext c; simp [U,T,Fintype.linearCombination_apply,Function.comp_def]
    rw [eq,Fintype.range_linearCombination]
    congr 1;ext a; simp [Set.mem_range,Function.comp_def,v,boxSpace,q]
  let V:=LinearMap.ker U
  let B:=Module.finBasis K V
  let H:=fun i=>T (B i).val
  refine ⟨_,H,?_,?_,?_⟩
  · have h:=U.finrank_range_add_finrank_ker
    rw [ru] at h
    simpa [V,Nat.add_comm,Module.finrank_fintype_fun_eq_card] using h
  · exact B.linearIndependent.map' (T.comp V.subtype) (LinearMap.ker_eq_bot.mpr (tv.fintypeLinearCombination_injective.comp Subtype.val_injective))
  · intro i
    refine ⟨Ideal.Quotient.eq_zero_iff_mem.mp (B i).property,?_⟩
    intro a ha
    by_contra out
    apply Finsupp.mem_support_iff.mp ha
    change (∑ j:S,(B i).val j • AddMonoidAlgebra.single j.val (1:K)).coeff a=0
    simp only [coeff_sum,Finsupp.finsetSum_apply,smul_single,smul_eq_mul,mul_one,coeff_single,Finsupp.single_apply]
    apply sum_eq_zero;intro j _
    simp [show j.val≠a from fun e=>out (e ▸ j.property)]
end EAC.ResultI.Weighted15.Wronskian16
end
