module
public import WeightedPairBank16
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

variable {F:Type} [Field F] [Algebra F K]
def coeffBox (v:J→K)(s:ℕ):Finset K:=univ.image fun e:J→Fin (s+1)=>∏j,v j^(e j).val
def coeffSpan (F:Type) [Field F] [Algebra F K](v:J→K)(s:ℕ):Submodule F K:=
  Submodule.span F (coeffBox v s:Set K)
instance (v:J→K)(s:ℕ):Module.Finite F (coeffSpan F v s):=
  Module.Finite.iff_fg.mpr <| Submodule.fg_span (coeffBox v s).finite_toSet
theorem coeff_one (v:J→K)(s:ℕ):1∈coeffSpan F v s:=by
  apply Submodule.subset_span
  exact mem_image.mpr ⟨fun _=>0,mem_univ _,by simp⟩
theorem coeff_mul (v:J→K)(s:ℕ)(j:J){z:K}(hz:z∈coeffSpan F v s):
    v j*z∈coeffSpan F v (s+1):=by
  induction hz using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨e,_,rfl⟩:=mem_image.mp hx
    let e' (k:J):Fin (s+1+1):=if k=j then (e k).succ else (e k).castSucc
    apply Submodule.subset_span
    refine mem_image.mpr ⟨e',mem_univ _,?_⟩
    have eq (k:J):v k^(e' k).val=(if k=j then v j else 1)*v k^(e k).val:=by
      by_cases h:k=j
      · subst k;simp [e',pow_succ,mul_comm]
      · simp [e',h]
    rw [show (∏k,v k^(e' k).val)=(∏k,((if k=j then v j else 1)*v k^(e k).val)) from prod_congr rfl fun k _=>eq k,prod_mul_distrib];simp
  | zero=>simp
  | add x y hx hy ih jh=>simpa [mul_add] using (coeffSpan F v (s+1)).add_mem ih jh
  | smul r x hx ih=>simpa [Algebra.smul_def,mul_left_comm] using (coeffSpan F v (s+1)).smul_mem r ih
theorem coeff_dim (v:J→K)(s:ℕ):0<Module.finrank F (coeffSpan F v s) ∧
    Module.finrank F (coeffSpan F v s)≤(s+1)^(Fintype.card J):=by
  constructor
  · by_contra! h
    have w:=finrank_zero_iff_forall_zero.mp (Nat.eq_zero_of_le_zero h) (⟨1,coeff_one v s⟩:coeffSpan F v s)
    exact one_ne_zero (congrArg Subtype.val w)
  · refine (finrank_span_finset_le_card (R:=F) (coeffBox v s)).trans ?_
    exact card_image_le.trans (by simp)
end EAC.ResultI.Weighted15.Wronskian16
end
