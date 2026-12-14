module

public import CutBasis
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.BooleanAlgebra

/-! Finite-difference cut comparison. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace CutBridge
open Finset
variable {V : Type*} [AddCommGroup V]


lemma flat_walk_gap {F : Family V} (hf : Smooth3 F) (u : V) :
    Flat (walk u F - F) := by
  rw [diff_central]
  intro v
  rw [map_smul, map_smul, hf u (-u) v, smul_zero]

def sweeps (l : List V) : Family V →ₗ[ℝ] Family V :=
  match l with
  | [] => LinearMap.id
  | u::r => (sweeps r).comp (walk u)

@[simp] lemma sweeps_nil (F : Family V) : sweeps [] F = F := rfl
@[simp] lemma sweeps_cons (F : Family V) (u : V) (l : List V) :
    sweeps (u::l) F = sweeps l (walk u F) := rfl

lemma cl_sweeps_eq {F G : Family V} (h : cl F = cl G) (l : List V) :
    cl (sweeps l F) = cl (sweeps l G) := by
  induction l generalizing F G with
  | nil => exact h
  | cons u l ih => exact ih (cl_walk_eq h u)

lemma cl_sweeps_flat {F : Family V} (hf : Flat F) (l : List V) :
    cl (sweeps l F) = cl F := by
  induction l with
  | nil => rfl
  | cons u l ih => exact (cl_sweeps_eq (hf.walk u) l).trans ih

lemma cl_sweeps_diff {F : Family V} (hf : Smooth3 F) (l : List V) :
    cl (sweeps l F - F) = (l.map (fun u => cl (walk u F - F))).sum := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [sweeps_cons, show sweeps l (walk u F) - F = sweeps l (walk u F - F) + (sweeps l F-F) by
          rw [map_sub, sub_add_sub_cancel], map_add, cl_sweeps_flat (flat_walk_gap hf u), ih,
        List.map_cons, List.sum_cons]

lemma cl_quadratic {F : Family V} (hf : Smooth3 F) (u v : V) (hu : trans (u+v) F = F)
    (n : ℕ) : cl (walk (n • u) F - F) = (-(n:ℝ)^2/2) • coeff hf v u := by
  rw [diff_central, map_smul]
  have same : trans (n • (u + v)) F = F := by
    induction n with
    | zero => funext m x; simp
    | succ n ih =>
      rw [succ_nsmul]
      have h : trans (n • (u+v) + (u+v)) F = trans (n • (u+v)) (trans (u+v) F) := by
        funext m x; simp [add_assoc]
      rw [h, hu, ih]
  have hv : diff (-(n • u)) F = diff (n • v) F := by
    funext m x
    simp only [diff_eval]
    have h := congrFun (congrFun same m) (x+ -(n • u))
    simp only [trans_eval, smul_add, add_assoc, neg_add_cancel_left] at h
    exact congrArg (fun z => z - F m x) h.symm
  rw [hv]
  change (-1/2:ℝ) • coeff hf (n • v) (n • u) = _
  rw [map_nsmul, coeff_symm, map_nsmul, coeff_symm hf u v, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  congr 1
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def disp (e : ι → V) (A : Finset ι) : V := ∑ i ∈ A, e i

def ori (A : Finset ι) (i j : ι) : ℝ := if i ∈ A then if j ∈ A then 0 else 1 else 0
def sep (A : Finset ι) (i j : ι) : ℝ := ori A i j + ori Aᶜ i j

lemma ori_sum {M : Type*} [AddCommGroup M] [Module ℝ M] (D : ι → ι → M) (A : Finset ι) :
    ∑ i, ∑ j, (ori A i j) • D i j = ∑ i ∈ A, ∑ j ∈ Aᶜ, D i j := by
  rw [← Finset.sum_subset (Finset.subset_univ A) (f := fun i => ∑ j, ori A i j • D i j) (by
      intro i _ hi
      simp [ori,hi])]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = ∑ j, if j ∈ Aᶜ then D i j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j ∈ A <;> simp [ori,h,hi]
    _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma coeff_sum {F : Family V} (hf : Smooth3 F) (e : ι → V) (A B : Finset ι) :
    coeff hf (disp e B) (disp e A) = ∑ i ∈ A, ∑ j ∈ B, cl (diff (e i) (diff (e j) F)) := by
  unfold disp
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_symm, map_sum]
  exact Finset.sum_congr rfl (fun j _ => congrArg cl (diff_comm _ _ _))

def testValue (e : ι → V) (F : Family V) (D : ι → ι → ℝ) : Family V :=
  ∑ i, ∑ j, D i j • diff (e i) (diff (e j) F)

lemma cl_cut {F : Family V} (hf : Smooth3 F) {e : ι → V} (he : trans (∑ i, e i) F = F)
    (A : Finset ι) (n : ℕ) :
    cl (walk (n • disp e A) F - F) =
     (-(n:ℝ)^2/4) • cl (testValue e F (sep A)) := by
  have hh : trans (disp e A + disp e Aᶜ) F = F := by
    unfold disp; rw [Finset.sum_add_sum_compl, he]
  have fwd := cl_quadratic hf _ _ hh n
  have hsum : testValue e F (sep A) =
    testValue e F (ori A) + testValue e F (ori Aᶜ) := by
    simp [testValue, sep, add_smul, Finset.sum_add_distrib]
  have hv (B : Finset ι) : cl (testValue e F (ori B)) =
      coeff hf (disp e Bᶜ) (disp e B) := by
    unfold testValue
    simp only [map_sum, map_smul]
    rw [coeff_sum]
    exact ori_sum (fun i j => cl (diff (e i) (diff (e j) F))) B
  rw [hsum, map_add, hv, hv, compl_compl, fwd, coeff_symm hf (disp e A) (disp e Aᶜ)]
  module
end CutBridge

