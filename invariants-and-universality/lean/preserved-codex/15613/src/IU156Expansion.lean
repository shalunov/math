module
public import IU156Identities
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Tactic.Abel

/-! Printed p. 297. With all triple products zero, a term is the sum of its
linear part and its ordered quadratic part. This expansion works over any
commutative coefficient ring and does not divide by two. -/
@[expose] public section
universe u v
namespace IU.Root.Ch17.JointGroups.Boundary.AdditiveWord
noncomputable section

variable {K : Type v} [CommRing K]

def linear : AdditiveWord K → ℕ → K
  | .zero, _ => 0
  | .var j, i => if i = j then 1 else 0
  | .neg p, i => -p.linear i
  | .add p q, i => p.linear i + q.linear i
  | .mul _ _, _ => 0
  | .smul k p, i => k * p.linear i

def quad : AdditiveWord K → ℕ → ℕ → K
  | .zero, _, _ | .var _, _, _ => 0
  | .neg p, i, j => -p.quad i j
  | .add p q, i, j => p.quad i j + q.quad i j
  | .mul p q, i, j => p.linear i * q.linear j
  | .smul k p, i, j => k * p.quad i j

def vars : AdditiveWord K → Finset ℕ
  | .zero => ∅
  | .var i => {i}
  | .neg p | .smul _ p => p.vars
  | .add p q | .mul p q => p.vars ∪ q.vars

variable {A : Type u} [AddCommGroup A] [Module K A] (F : A →ₗ[K] A →ₗ[K] A)

theorem eval_on_vars (p : AdditiveWord K) (s : Finset ℕ) (hs : p.vars ⊆ s) (v : ℕ → A) :
    p.eval (fun x y => F x y) (fun k x => k • x) (fun i => if i ∈ s then v i else 0) =
    p.eval (fun x y => F x y) (fun k x => k • x) v := by
  induction p with
  | zero => rfl
  | var i => exact ite_eq_left (hs (Finset.mem_singleton_self i))
  | neg p ih | smul _ p ih => rw [eval, eval, ih hs]
  | add p q ih jh | mul p q ih jh =>
    rw [vars, Finset.union_subset_iff] at hs
    rw [eval, eval, ih hs.1, jh hs.2]

def expand (p : AdditiveWord K) (s : Finset ℕ) (v : ℕ → A) :=
  (∑ i ∈ s, p.linear i • v i) +
   ∑ i ∈ s, ∑ j ∈ s, p.quad i j • F (v i) (v j)

theorem eval_cut (hl : ∀ x y z, F (F x y) z = 0) (hr : ∀ x y z, F x (F y z) = 0)
    (p : AdditiveWord K) (s : Finset ℕ) (v : ℕ → A) :
    p.eval (fun x y => F x y) (fun k x => k • x) (fun i => if i ∈ s then v i else 0) =
      expand F p s v := by
  induction p with
  | zero => simp [eval, expand, linear, quad]
  | var i => simp [eval, expand, linear, quad, ite_smul]
  | neg p ih =>
    rw [eval, ih]
    simp only [expand, linear, quad, neg_smul, Finset.sum_neg_distrib]
    abel
  | add p q ih jh =>
    rw [eval, ih, jh]
    simp only [expand, linear, quad, add_smul, Finset.sum_add_distrib]
    abel
  | smul k p ih =>
    rw [eval, ih]
    simp only [expand, linear, quad, smul_add, Finset.smul_sum, mul_smul]
  | mul p q ih jh =>
    rw [eval, ih, jh]
    simp only [expand, linear, quad, LinearMap.map_add₂, LinearMap.map_sum₂,
      LinearMap.map_smul₂, hl, smul_zero, Finset.sum_const_zero, add_zero]
    simp only [map_add, map_sum, map_smul, hr, smul_zero,
      zero_smul, Finset.sum_const_zero, add_zero, zero_add, Finset.smul_sum, mul_smul]

theorem expand_insert (p : AdditiveWord K) (s : Finset ℕ) (v : ℕ → A) {i : ℕ} (hi : i ∉ s) :
    expand F p (insert i s) v = expand F p s v +
      (p.linear i • v i + p.quad i i • F (v i) (v i)) +
      ∑ j ∈ s, (p.quad i j • F (v i) (v j) + p.quad j i • F (v j) (v i)) := by
  simp only [expand, Finset.sum_insert hi, Finset.sum_add_distrib]
  abel

#print axioms eval_cut
#print axioms expand_insert
end
end IU.Root.Ch17.JointGroups.Boundary.AdditiveWord
