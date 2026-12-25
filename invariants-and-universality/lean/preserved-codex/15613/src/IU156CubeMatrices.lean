module
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-! The alternating cube of Theorem 15.6.1, p. 300. Indicators, the
inactivity count and the matrices on the free space of roles. -/
@[expose] public section
open scoped Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Cube
noncomputable section

inductive Role (I : Type u) where
  | A (i : I)
  | C (i : I)
  | W (i : I)

abbrev E (K I : Type u) [Field K] := Role I →₀ K
abbrev D (K I : Type u) [Field K] := I →₀ K
abbrev V (K I : Type u) [Field K] := D K I × E K I × E K I

variable (K : Type u) [Field K] {I : Type u}

theorem two_eq_neg_one [CharP K 3] : (2 : K) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  exact (show (2 : K) + 1 = (3 : ℕ) by norm_num).trans (CharP.cast_eq_zero K 3)

theorem two_ne [CharP K 3] : (2 : K) ≠ 0 := by
  rw [two_eq_neg_one]
  exact neg_ne_zero.mpr one_ne_zero

def unit (a : Role I) : E K I := Finsupp.single a 1

def p : E K I →ₗ[K] K :=
  Finsupp.linearCombination K (fun a => match a with
    | .A _ | .C _ => 0
    | .W _ => 1)

def z (i j k : I) : E K I := unit K (.A i) + unit K (.C j) + unit K (.W k)

theorem p_z (i j k : I) : p K (z K i j k) = 1 := by
  simp [p,z,unit]

def B : E K I →ₗ[K] E K I →ₗ[K] K := (p K).smulRight (p K)

theorem B_apply (x y : E K I) : B K x y = p K x * p K y := rfl

theorem B_z (i j k : I) : B K (z K i j k) (z K i j k) = 1 := by
  rw [B_apply,p_z,one_mul]

variable [LinearOrder I] (f : I → I → Bool)

def inactive (β : I) : Role I → Prop
  | .A i => β ≤ i
  | .C j => j ≤ β
  | .W k => k ≤ β ∨ f β k = false

def q (β : I) : E K I →ₗ[K] K :=
  Finsupp.linearCombination K (fun a => if inactive f β a then 1 else 0)

theorem q_unit (β : I) (a : Role I) :
    q K f β (unit K a) = if inactive f β a then 1 else 0 := by
  simp [q,unit]

/-- At least one and at most two inactive roles. -/
theorem q_count {i j k : I} (hij : i < j)
    (hz : ∀ t ∈ Set.Icc i j, f t k = false) (β : I) :
    q K f β (z K i j k) = 1 ∨ q K f β (z K i j k) = 2 := by
  simp only [z,map_add,q_unit,inactive]
  by_cases hi : β ≤ i
  · have hj : ¬ j ≤ β := (hi.trans_lt hij).not_ge
    by_cases hw : k ≤ β ∨ f β k = false <;> simp [hi,hj,hw,one_add_one_eq_two]
  · by_cases hj : j ≤ β
    · by_cases hw : k ≤ β ∨ f β k = false <;> simp [hi,hj,hw,one_add_one_eq_two]
    · have hw := hz β ⟨le_of_not_ge hi, le_of_not_ge hj⟩
      simp [hi,hj,hw]

def matrix (β : I) : E K I →ₗ[K] E K I →ₗ[K] K :=
  B K - (q K f β).smulRight (q K f β)

theorem matrix_apply (β : I) (x y : E K I) :
    matrix K f β x y = B K x y - q K f β x * q K f β y := rfl

theorem row {β : I} {a : Role I} (ha : ¬inactive f β a) (y : E K I) :
    matrix K f β (unit K a) y = B K (unit K a) y := by
  rw [matrix_apply,q_unit,ite_eq_right ha,zero_mul,sub_zero]

theorem col {β : I} {a : Role I} (ha : ¬inactive f β a) (x : E K I) :
    matrix K f β x (unit K a) = B K x (unit K a) := by
  rw [matrix_apply,q_unit,ite_eq_right ha,mul_zero,sub_zero]

theorem matrix_z [CharP K 3] {i j k : I} (hij : i < j)
    (hz : ∀ t ∈ Set.Icc i j, f t k = false) (β : I) :
    matrix K f β (z K i j k) (z K i j k) = 0 := by
  rw [matrix_apply,B_z]
  rcases q_count K f hij hz β with h | h
  · rw [h,one_mul,sub_self]
  · rw [h,two_eq_neg_one,neg_mul_neg,one_mul,sub_self]

/-- Extend the control matrices linearly on the free control space D. -/
def matrices : D K I →ₗ[K] E K I →ₗ[K] E K I →ₗ[K] K :=
  Finsupp.linearCombination K (matrix K f)

theorem matrices_basis (β : I) : matrices K f (Finsupp.single β 1) = matrix K f β := by
  simp [matrices]

theorem matrices_z [CharP K 3] {i j k : I} (hij : i < j)
    (hz : ∀ t ∈ Set.Icc i j, f t k = false) (d : D K I) :
    matrices K f d (z K i j k) (z K i j k) = 0 := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp only [map_add,LinearMap.add_apply,hd,he,add_zero]
  | single β a =>
    simp only [matrices,Finsupp.linearCombination_single,LinearMap.smul_apply,
      matrix_z K f hij hz,smul_zero]

#print axioms matrices_z
end
end IU.Root.Ch17.JointGroups.Boundary.Cube
