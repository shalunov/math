module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! Entanglement graph: if no pair crosses a cut, the entire tensor
factors across the cut. The proof is algebraic and uses no limiting argument:
when a pivot vanishes we use the sum of the old and new covectors instead. -/
open Finset
noncomputable section
namespace Marginal.Seed

variable {L : Type} [DecidableEq L] {D : L → Type} [∀ p, Add (D p)]
abbrev Product (D : L → Type) := ∀ p, D p

def replace (S : Finset L) (x y : Product D) : Product D :=
  fun p => if p ∈ S then y p else x p

def AdditiveAt (F : Product D → ℂ) : Prop :=
  ∀ (i : L) (x : Product D) (a b : D i),
  F (Function.update x i (a+b)) = F (Function.update x i a) + F (Function.update x i b)

def Indep (F : Product D → ℂ) (U V : Finset L) : Prop :=
  ∀ x y z : Product D, F x ≠ 0 →
    F x * F (replace V (replace U x y) z) = F (replace U x y) * F (replace V x z)

@[simp] lemma replace_empty (x y : Product D) : replace ∅ x y = x := by
  funext i; simp [replace]

lemma replace_one (i : L) (x y : Product D) :
    replace {i} x y = Function.update x i (y i) := by
  funext j
  by_cases h : j=i
  · subst j; simp [replace]
  · simp [replace,h]

lemma replace_insert {j : L} {V : Finset L} (x y : Product D) :
    replace (insert j V) x y = Function.update (replace V x y) j (y j) := by
  funext i
  by_cases h : i=j
  · subst i; simp [replace]
  · simp [replace,h]

lemma replace_update (x y : Product D) {j : L} {V : Finset L} (h : j ∉ V) (v : D j) :
    replace V (Function.update x j v) y = Function.update (replace V x y) j v := by
  funext i
  by_cases e : i=j
  · subst i; simp [replace,h]
  · simp [replace,e]

lemma independent_swap {F : Product D → ℂ} {U V : Finset L}
    (hd : Disjoint U V) (h : Indep F U V) : Indep F V U := by
  intro x z y hx
  have hh : replace U (replace V x z) y = replace V (replace U x y) z := by
    funext j
    by_cases hu : j ∈ U
    · have hv : j ∉ V := disjoint_left.mp hd hu
      simp [replace,hu,hv]
    · simp [replace,hu]
  rw [hh,mul_comm (F (replace V x z)), h x y z hx]

lemma assemble {F : Product D → ℂ} (ha : AdditiveAt F) {U V : Finset L}
    (hd : Disjoint U V) (h : ∀ j ∈ V, Indep F U {j}) : Indep F U V := by
  induction V using Finset.induction_on with
  | empty =>
    intro x y z hx
    simp [mul_comm]
  | @insert j T hj ih =>
    have hU : j ∉ U := fun hj' => disjoint_left.mp hd hj' (mem_insert_self _ _)
    have hT := ih (Disjoint.mono_right (subset_insert _ _) hd)
      (fun i hi => h i (mem_insert_of_mem hi))
    intro x y z hx
    rw [replace_insert,replace_insert]
    have step (v : D j) (hpos : F (Function.update x j v) ≠ 0) :
        F x * F (Function.update (replace T (replace U x y) z) j v) =
        F (replace U x y) * F (Function.update (replace T x z) j v) := by
      have h1 := h j (mem_insert_self _ _) x y (Function.update x j v) hx
      rw [replace_one,replace_one,Function.update_self] at h1
      have h2 := hT (Function.update x j v) y z hpos
      rw [replace_update _ _ hU,replace_update _ _ hj,replace_update _ _ hj] at h2
      apply mul_left_cancel₀ hpos
      linear_combination F x * h2 + F (Function.update (replace T x z) j v) * h1
    by_cases hh : F (Function.update x j (z j)) = 0
    · have hn : F (Function.update x j (x j + z j)) ≠ 0 := by
        rw [ha,Function.update_eq_self,hh,add_zero]
        exact hx
      have h3 := step _ hn
      have h4 := hT x y z hx
      have e1 : Function.update (replace T (replace U x y) z) j (x j) =
          replace T (replace U x y) z := by
        simpa [show replace T (replace U x y) z j = x j by simp [replace,hj,hU]] using
          Function.update_eq_self j (replace T (replace U x y) z)
      have e2 : Function.update (replace T x z) j (x j) = replace T x z := by
        simpa [show replace T x z j = x j by simp [replace,hj]] using
          Function.update_eq_self j (replace T x z)
      rw [ha,ha,e1,e2] at h3
      linear_combination h3 - h4
    exact step _ hh

theorem cut {F : Product D → ℂ} (ha : AdditiveAt F) {U V : Finset L}
    (hd : Disjoint U V) (h : ∀ i ∈ U, ∀ j ∈ V, Indep F {i} {j}) :
    Indep F U V := by
  apply independent_swap hd.symm
  apply assemble ha hd.symm
  intro i hi
  have h' : Disjoint ({i} : Finset L) V := disjoint_singleton_left.mpr (disjoint_left.mp hd hi)
  exact independent_swap h' (assemble ha h' (h i hi))

#print axioms cut
end Marginal.Seed
end
