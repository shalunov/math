module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-! Discrete smoothing for symmetric submodular functions. A field F(m,x) is
computed up to a uniformly bounded additive error, independently of the
smoothing parameter and the location. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace CutBridge
open Finset
variable {V : Type*} [AddCommGroup V]

abbrev Family (V : Type*) := ℕ → V → ℝ

def bounded (V : Type*) : Submodule ℝ (Family V) where
  carrier := {F | ∃ C : ℝ, ∀ m x, |F m x| ≤ C}
  zero_mem' := ⟨0, fun m x => by simp⟩
  add_mem' := by
    rintro F G ⟨a, ha⟩ ⟨b,hb⟩
    exact ⟨a+b, fun m x => (abs_add_le _ _).trans (add_le_add (ha m x) (hb m x))⟩
  smul_mem' := by
    rintro a F ⟨c,hc⟩
    refine ⟨|a| * c, fun m x => ?_⟩
    change |a * F m x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc m x) (abs_nonneg _)

abbrev Classes (V : Type*) := Family V ⧸ bounded V
abbrev cl {V : Type*} : Family V →ₗ[ℝ] Classes V := (bounded V).mkQ

omit [AddCommGroup V] in
theorem cl_zero {F : Family V} :
    cl F = 0 ↔ ∃ C : ℝ, ∀ m x, |F m x| ≤ C := by
  change (bounded V).mkQ F = 0 ↔ F ∈ bounded V
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

def trans (u : V) : Family V →ₗ[ℝ] Family V where
  toFun F m x := F m (x+u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diff (u : V) := trans u - LinearMap.id
def walk (u : V) := (1/2:ℝ) • (trans u + trans (-u))

@[simp] lemma trans_eval (u : V) (F : Family V) (m x) :
    trans u F m x = F m (x+u) := rfl
@[simp] lemma diff_eval (u : V) (F : Family V) (m x) :
    diff u F m x = F m (x+u) - F m x := rfl
@[simp] lemma walk_eval (u : V) (F : Family V) (m x) :
    walk u F m x = (1/2:ℝ)*(F m (x+u) + F m (x+ -u)) := rfl

lemma diff_comm (u v : V) (F : Family V) : diff u (diff v F) = diff v (diff u F) := by
  funext m x
  simp only [diff_eval, add_assoc, add_comm u v]
  ring

lemma diff_sum (u v : V) (F : Family V) :
    diff (u+v) F = diff u F + diff v F + diff u (diff v F) := by
  funext m x
  simp only [diff_eval, Pi.add_apply, add_assoc]
  ring

lemma diff_central (u : V) (F : Family V) :
    walk u F - F = (-1/2:ℝ) • diff u (diff (-u) F) := by
  funext m x
  simp only [Pi.sub_apply, walk_eval, Pi.smul_apply, smul_eq_mul, diff_eval, add_assoc,
    add_neg_cancel, add_zero]
  ring

lemma cl_trans_zero {F : Family V} (hf : cl F = 0) (u : V) : cl (trans u F) = 0 := by
  obtain ⟨c, hc⟩ := cl_zero.mp hf
  exact cl_zero.mpr ⟨c,fun m x => hc m (x+u)⟩

lemma cl_diff_zero {F : Family V} (hf : cl F = 0) (u : V) : cl (diff u F) = 0 := by
  change cl (trans u F - F) = 0
  rw [map_sub, cl_trans_zero hf, hf, sub_zero]

def Flat (F : Family V) : Prop := ∀ u : V, cl (diff u F) = 0
def Smooth3 (F : Family V) : Prop := ∀ u v, Flat (diff u (diff v F))

lemma Flat.walk {F : Family V} (hf : Flat F) (u : V) : cl (walk u F) = cl F := by
  rw [← sub_eq_zero, ← map_sub, diff_central, map_smul,
      cl_diff_zero (hf (-u)), smul_zero]

lemma cl_walk_eq {F G : Family V} (h : cl F = cl G) (u : V) :
    cl (walk u F) = cl (walk u G) := by
  have h' : cl (F-G) = 0 := by rw [map_sub, h, sub_self]
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  change cl ((1/2:ℝ) • (trans u (F-G) + trans (-u) (F-G))) = 0
  rw [map_smul, map_add, cl_trans_zero h', cl_trans_zero h', add_zero, smul_zero]

lemma cl_bilin_left {F : Family V} (h : Smooth3 F) (u v w : V) :
    cl (diff (u+v) (diff w F)) = cl (diff u (diff w F)) + cl (diff v (diff w F)) := by
  rw [diff_sum, map_add, map_add, h v w u, add_zero]

def coeff {F : Family V} (h : Smooth3 F) (w : V) : V →+ Classes V where
  toFun u := cl (diff u (diff w F))
  map_zero' := by
    have e : diff (0:V) (diff w F) = 0 := by funext m x; simp
    rw [e, map_zero]
  map_add' u v := cl_bilin_left h u v w

lemma coeff_symm {F : Family V} (h : Smooth3 F) (u v : V) :
    coeff h u v = coeff h v u := congrArg cl (diff_comm v u F)
end CutBridge

