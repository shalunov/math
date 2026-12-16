module

public import SeedNetwork
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Matrix.Mul

@[expose] public section


/-! A two-row local filter extracted from each edge. Multiplication by
the adjugate avoids division and keeps the nonzero success weight explicit. -/
open Finset Matrix
noncomputable section
namespace Marginal.Seed
variable {L : Type} [Fintype L] [DecidableEq L]
  {D : L → Type} [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)]

lemma contract_row (v : Product D → ℂ) (i : L) (x : Cov D)
    (a b : D i → ℂ) (r s : ℂ) :
    contract v (Function.update x i (r • a + s • b)) =
      r * contract v (Function.update x i a) + s * contract v (Function.update x i b) := by
  have row (t : Product D) (c : D i → ℂ) :
      (∏ j, (Function.update x i c) j (t j)) =
      c (t i) * ∏ j ∈ univ.erase i, x j (t j) := by
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    apply prod_congr rfl;intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [contract,row,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl;intro j _
  ring

def covRows {i j : L} (x : Cov D) (a : Bool → D i → ℂ) (b : Bool → D j → ℂ)
    (k : Bool × Bool) : Cov D := Function.update (Function.update x j (b k.2)) i (a k.1)

def edgeMatrix {i j : L} (x : Cov D) (a : Bool → D i → ℂ) (b : Bool → D j → ℂ) :
    Matrix (Bool × Bool) (Product D) ℂ :=
  Matrix.of fun k t => ∏ p, (covRows (i:=i) (j:=j) x a b k) p (t p)

def pair (r : ℂ) (k : Bool × Bool) := if k.1=k.2 then r else 0

lemma apply_edge {i j : L} (x : Cov D) (a : Bool → D i → ℂ) (b : Bool → D j → ℂ)
    (v : Product D → ℂ) (k : Bool × Bool) :
    ((edgeMatrix (i:=i) (j:=j) x a b).mulVec v) k = contract v (covRows (i:=i) (j:=j) x a b k) := by
  simp only [Matrix.mulVec,dotProduct,edgeMatrix,Matrix.of_apply,contract]
  exact sum_congr rfl fun t _ => mul_comm _ _

theorem raw_filter {v : Product D → ℂ} {i j : L} (he : Edge v i j) :
    ∃ (x : Cov D) (a : Bool → D i → ℂ) (b : Bool → D j → ℂ) (r : ℂ),
      r ≠ 0 ∧ (edgeMatrix (i:=i) (j:=j) x a b).mulVec v = pair r := by
  obtain ⟨ne,h⟩ := he
  unfold Indep at h
  push Not at h
  obtain ⟨x,y,z,_,hdet⟩ := h
  let A := contract v x
  let B := contract v (Function.update x j (z j))
  let C := contract v (Function.update x i (y i))
  let E := contract v (Function.update (Function.update x j (z j)) i (y i))
  have hs : Function.update (Function.update x i (y i)) j (z j) =
      Function.update (Function.update x j (z j)) i (y i) := by
    funext k
    by_cases hk : k=i
    · subst k; simp [ne]
    by_cases hj : k=j
    · subst k; simp [Ne.symm ne]
    simp [hk,hj]
  simp only [replace_one,hs] at hdet
  have hr : A * E - C * B ≠ 0 := sub_ne_zero.mpr hdet
  let a : Bool → D i → ℂ := fun w =>
    if w then (-C) • x i + A • y i else E • x i + (-B) • y i
  let b : Bool → D j → ℂ := fun w => if w then z j else x j
  refine ⟨x,a,b,A*E-C*B,hr,?_⟩
  funext k
  rw [apply_edge]
  have hw : Function.update (Function.update x j (z j)) i (x i) =
      Function.update x j (z j) := by
    simpa only [Function.update_of_ne ne] using Function.update_eq_self i (Function.update x j (z j))
  obtain ⟨k,l⟩ := k
  cases k <;> cases l <;>
    simp only [pair,covRows,a,b,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,
      Function.update_eq_self,contract_row,hw] <;>
    simp only [A,B,C,E] <;> ring

#print axioms raw_filter
end Marginal.Seed
end
