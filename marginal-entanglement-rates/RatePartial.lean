module

public import SeedInstrument
public import RateClose
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-! Dependent tensor products and one-coordinate partial trace. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {L : Type} [Fintype L] [DecidableEq L] {D : L → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

abbrev Others (D : L → Type) (i : L) := ∀ j : { j : L // j≠i }, D j
def rest (i : L) (x : Product D) : Others D i := (Equiv.piSplitAt i D x).2

def scopedOp (i : L) (M : Op (D i)) : ∀ j, Op (D j) :=
  Function.update (fun j => 1 : ∀ j, Op (D j)) i M

def act (i : L) (M : Op (D i)) : Op (Product D) := tensor (scopedOp (D:=D) i M)

@[simp] lemma local_same (i : L) (M : Op (D i)) : scopedOp (D:=D) i M i = M :=
  Function.update_self ..
lemma local_other (i : L) (M : Op (D i)) {j : L} (hj : j ≠ i) :
    scopedOp (D:=D) i M j = 1 := Function.update_of_ne hj ..

lemma act_one (i : L) : act (D:=D) i 1 = 1 := by
  have h : scopedOp (D:=D) i 1 = (fun j => 1) := by
    funext j
    by_cases he : j=i
    · subst j;simp
    exact local_other _ _ he
  rw [act,h,tensor_one]

lemma act_apply (i : L) (M : Op (D i)) (x y : Product D) :
    act i M x y = if rest i x = rest i y then M (x i) (y i) else 0 := by
  rw [act,tensor,of_apply,← mul_prod_erase _ _ (mem_univ i),local_same]
  by_cases e : rest i x = rest i y
  · rw [if_pos e]
    have h : (∏ j ∈ univ.erase i, scopedOp (D:=D) i M j (x j) (y j)) = 1 := by
      apply prod_eq_one;intro j hj
      have hn := (mem_erase.mp hj).1
      have hj' : x j=y j := congrFun e ⟨j,hn⟩
      rw [local_other _ _ hn,Matrix.one_apply,if_pos hj']
    rw [h,mul_one]
  · rw [if_neg e]
    obtain ⟨j,hj⟩ : ∃ j : {j // j ≠ i}, x j ≠ y j := by
      by_contra! hh;exact e (funext hh)
    have h : (∏ k ∈ univ.erase i, scopedOp (D:=D) i M k (x k) (y k)) = 0 := by
      apply prod_eq_zero (mem_erase.mpr ⟨j.property,mem_univ _⟩)
      rw [local_other _ _ j.property,Matrix.one_apply,if_neg hj]
    rw [h,mul_zero]

def insertAt (i : L) (r : Others D i) (a : D i) := (Equiv.piSplitAt i D).symm (a,r)

def marginal (i : L) (ρ : Op (Product D)) : Op (D i) :=
  ∑ r : Others D i, ρ.submatrix (insertAt i r) (insertAt i r)

lemma marginal_nonneg (i : L) {ρ : Op (Product D)} (h : 0 ≤ ρ) :
    0 ≤ marginal i ρ := sum_nonneg fun _ _ => (h.posSemidef.submatrix _).nonneg

lemma sub_apply (i : L) (M : Op (D i)) (a b : D i) (r s : Others D i) :
    act (D:=D) i M (insertAt i r a) (insertAt i s b) =
      if r=s then M a b else 0 := by
  rw [act_apply]
  have h (a : D i) (r : Others D i) : Equiv.piSplitAt i D (insertAt i r a)=(a,r) :=
    Equiv.apply_symm_apply _ _
  have he (a : D i) (r : Others D i) : insertAt i r a i = a := congrArg Prod.fst (h a r)
  simp only [rest,h,he]

lemma marginal_trace (i : L) (ρ : Op (Product D)) (M : Op (D i)) :
    Matrix.trace (ρ * act i M) = Matrix.trace (marginal i ρ * M) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  rw [← Equiv.sum_comp (Equiv.piSplitAt i D).symm,Fintype.sum_prod_type]
  apply sum_congr rfl;intro a _
  conv_lhs =>
    arg 2;ext r
    rw [← Equiv.sum_comp (Equiv.piSplitAt i D).symm,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl;intro b _
  change (∑ r, ∑ s, ρ (insertAt i r a) (insertAt i s b) *
    act (D:=D) i M (insertAt i s b) (insertAt i r a)) = _
  simp only [sub_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,marginal,
    Matrix.sum_apply,submatrix_apply,Finset.sum_mul]

lemma marginal_prob (i : L) (ρ : Op (Product D)) (M : Op (D i)) :
    prob ρ (act i M) = prob (marginal i ρ) M := by rw [prob,prob,marginal_trace]

lemma marginal_state (i : L) {ρ : Op (Product D)} (h : State ρ) :
    State (marginal i ρ) := by
  refine ⟨marginal_nonneg i h.1,?_⟩
  rw [← marginal_prob,act_one];exact h.2

#print axioms marginal_prob
#print axioms marginal_state
end Marginal.Seed
end
