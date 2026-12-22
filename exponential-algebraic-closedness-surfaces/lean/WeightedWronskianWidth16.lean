module
public import WeightedWronskianBank16
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Matrix AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

theorem genuine_term (α:J→Fin b→ℤ)(c:ι→J→K)(v:J→ι→K)
    (μ:Fin b→ℤ)(hm:μ∈(shiftedDet α c v).coeff.support):
    ∃σ:ι→J,Function.Injective σ ∧ μ=leftOver α σ:=by
  classical
  by_contra! h
  apply (Finsupp.mem_support_iff.mp hm)
  rw [residual_expansion,coeff_sum,Finsupp.finsetSum_apply]
  apply sum_eq_zero;intro σ _
  split_ifs with e
  · simp [coeff_single,Finsupp.single_apply,Ne.symm (h σ e)]
  · rfl

theorem negative_missing (α:J→Fin b→ℤ)(σ:ι→J)(inj:Function.Injective σ):
    leftOver α σ= -∑j∈(univ \ univ.image σ),α j:=by
  classical
  have entered_eq:entered α σ=∑j∈univ.image σ,α j:=by
    unfold entered;rw [Finset.sum_image (fun i _ j _ eq=>inj eq)]
  have split:=Finset.sum_sdiff (univ.image σ).subset_univ (f:=α)
  unfold leftOver total;rw [entered_eq,←split];abel

theorem sharp_width (α:J→Fin b→ℤ)(c:ι→J→K)(v:J→ι→K)(d:ℕ)
    (pos:∀j k,0≤α j k)(budget:∀j,∑k,α j k≤d):
    ∀μ∈(shiftedDet α c v).coeff.support,
      (∀k,μ k≤0) ∧ ∑k,|μ k|≤ d*(Fintype.card J-Fintype.card ι:ℕ):=by
  classical
  intro μ hm
  obtain ⟨σ,inj,rfl⟩:=genuine_term α c v μ hm
  let rest:Finset J:=univ \ univ.image σ
  have sz:rest.card=Fintype.card J-Fintype.card ι:=by
    dsimp only [rest];rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective univ inj];simp
  have coord(k):leftOver α σ k= -∑j∈rest,α j k:=by
    rw [negative_missing α σ inj];simp [rest]
  have nonpos k:leftOver α σ k≤0:=by rw [coord];exact neg_nonpos.mpr (sum_nonneg (fun j _=>pos j k))
  refine ⟨nonpos,?_⟩
  simp_rw [abs_of_nonpos (nonpos _),coord,neg_neg]
  rw [sum_comm]
  calc
    _≤∑_j∈rest,(d:ℤ):=sum_le_sum (fun j _=>budget j)
    _= _:=by simp [sz];ring
end EAC.ResultI.Weighted15.Wronskian16
end
