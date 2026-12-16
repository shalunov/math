module

public import SeedCut
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.ByContra

@[expose] public section


/-! A graph of product filters. Absence of an edge across a cut forces an
actual product factorization of the tensor coefficients, including zeros. -/
open Finset
noncomputable section
namespace Marginal.Seed
variable {L : Type} [Fintype L] [DecidableEq L]
  {D : L → Type} [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)]

abbrev Cov (D : L → Type) := ∀ i, D i → ℂ
def contract (v : Product D → ℂ) (x : Cov D) : ℂ := ∑ r, v r * ∏ i, x i (r i)
def coord (r : Product D) : Cov D := fun i a => if r i = a then 1 else 0

lemma contract_add (v : Product D → ℂ) : AdditiveAt (contract v) := by
  intro i x a b
  have row (r : Product D) (c : D i → ℂ) :
      (∏ j, (Function.update x i c) j (r j)) =
      c (r i) * ∏ j ∈ univ.erase i, x j (r j) := by
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    apply prod_congr rfl;intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [contract,row,Pi.add_apply,add_mul,mul_add,sum_add_distrib]

lemma contract_coord (v : Product D → ℂ) (r : Product D) : contract v (coord r) = v r := by
  simp only [contract,coord,Fintype.prod_ite_zero,prod_const_one,← funext_iff]
  simp

lemma coord_replace (r s : Product D) (U : Finset L) :
    replace U (coord r) (coord s) = coord (replace U r s) := by
  funext i a
  by_cases h : i ∈ U <;> simp [replace,coord,h]

/-- Factorization with actual amplitudes supported on the two sides. -/
def Factors (v : Product D → ℂ) (U : Finset L) :=
  ∃ a b : Product D → ℂ, (∀ x y : Product D, (∀ i ∈ U, x i=y i) → a x = a y) ∧
    (∀ x y : Product D, (∀ i ∉ U, x i=y i) → b x = b y) ∧
    ∀ x, v x = a x * b x

def Edge (v : Product D → ℂ) (i j : L) : Prop :=
  i ≠ j ∧ ¬ Indep (contract v) {i} {j}

lemma factors_if_no_edge (v : Product D → ℂ) (U : Finset L)
    (hn : ∀ i ∈ U, ∀ j ∉ U, ¬ Edge v i j) : Factors v U := by
  let V := univ \ U
  have hd : Disjoint U V := by simp [V,Finset.disjoint_left]
  have hc : Indep (contract v) U V := by
    apply cut (contract_add v) hd
    intro i hi j hj
    have hj' : j ∉ U := (mem_sdiff.mp hj).2
    by_contra h
    exact hn i hi j hj' ⟨fun e => hj' (e ▸ hi),h⟩
  by_cases hzero : ∀ x, v x = 0
  · exact ⟨fun _ => 0,fun _ => 0,fun _ _ _ => rfl,fun _ _ _ => rfl,by simp [hzero]⟩
  push Not at hzero
  obtain ⟨r,hr⟩ := hzero
  refine ⟨fun x => v (replace U r x),fun x => v (replace V r x) / v r,?_,?_,?_⟩
  · intro x y hxy
    have e : replace U r x = replace U r y := by
      funext i; by_cases hi : i ∈ U <;> simp [replace,hi,hxy]
    exact congrArg v e
  · intro x y hxy
    have e : replace V r x = replace V r y := by
      funext i; by_cases hi : i ∈ U <;> simp [replace,V,hi,hxy]
    exact congrArg (fun t => v t/v r) e
  · intro x
    have e : replace V (replace U r x) x = x := by
      funext i; by_cases hi : i ∈ U <;> simp [replace,V,hi]
    have h := hc (coord r) (coord x) (coord x) (by rwa [contract_coord])
    simp only [coord_replace,e,contract_coord] at h
    rw [← mul_div_assoc,← h,mul_comm (v r),mul_div_cancel_right₀ _ hr]

def Genuine (v : Product D → ℂ) : Prop :=
  ∀ U : Finset L, U.Nonempty → (univ \ U).Nonempty → ¬Factors v U

lemma crossing (v : Product D → ℂ) (h : Genuine v) (U : Finset L)
    (hu : U.Nonempty) (hv : (univ \ U).Nonempty) :
    ∃ i ∈ U, ∃ j ∉ U, Edge v i j := by
  by_contra! hh
  exact h U hu hv (factors_if_no_edge v U hh)

lemma connected (v : Product D → ℂ) (h : Genuine v) (i j : L) :
    Relation.ReflTransGen (Edge v) i j := by
  classical
  by_contra hj
  let U : Finset L := univ.filter (Relation.ReflTransGen (Edge v) i)
  have hi : i ∈ U := mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩
  have hj' : j ∈ univ \ U := mem_sdiff.mpr ⟨mem_univ _,fun e => hj (mem_filter.mp e).2⟩
  obtain ⟨a,ha,b,hb,he⟩ := crossing v h U ⟨i,hi⟩ ⟨j,hj'⟩
  exact hb (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.tail he⟩)

#print axioms factors_if_no_edge
#print axioms connected
end Marginal.Seed
end
