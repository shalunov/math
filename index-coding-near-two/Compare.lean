module

public import CutForms
public import Flat

/-! Finite-difference cut comparison. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace CutBridge
open Finset
variable {V : Type*} [AddCommGroup V]


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def itinerary (e : ι → V) (n : ℕ) (l : List (Finset ι)) : List V :=
  l.map fun A => n • disp e A

def crossings (l : List (Finset ι)) (i j : ι) : ℝ := (l.map (fun A => sep A i j)).sum

def energy (e : ι → V) (F : Family V) (n : ℕ) (l : List (Finset ι)) : Family V :=
  (-1/4:ℝ) • testValue e F (fun i j => (n:ℝ)^2 * crossings l i j)

lemma energy_cons (e : ι → V) (F : Family V) (n : ℕ) (A : Finset ι)
    (l : List (Finset ι)) :
    energy e F n (A::l) =
    (-(n:ℝ)^2/4) • testValue e F (sep A) + energy e F n l := by
  unfold energy testValue
  simp only [crossings, List.map_cons,List.sum_cons, mul_add, add_smul, sum_add_distrib,
    smul_add, Finset.smul_sum, smul_smul]
  have h : (-1/4:ℝ)*(n:ℝ)^2 = -(n:ℝ)^2/4 := by ring
  simp only [mul_assoc, ← h]

lemma cl_sweeps_energy {F : Family V} (hf : Smooth3 F) {e : ι → V}
    (he : trans (∑ i, e i) F = F) (n : ℕ) (l : List (Finset ι)) :
    cl (sweeps (itinerary e n l) F - F) = cl (energy e F n l) := by
  rw [cl_sweeps_diff hf]
  induction l with
  | nil => simp [itinerary, energy,testValue,crossings]
  | cons A l ih =>
    rw [show itinerary e n (A::l) = n • disp e A :: itinerary e n l by rfl,
      List.map_cons, List.sum_cons, ih, cl_cut hf he, energy_cons, map_add, map_smul]

def Mixed (F : Family V) (e : ι → V) : Prop :=
  ∀ i j, i ≠ j → ∀ m x, diff (e i) (diff (e j) F) m x ≤ 0

lemma crossings_self (l : List (Finset ι)) (i : ι) : crossings l i i = 0 := by
  induction l with
  | nil => rfl
  | cons A l ih =>
    change sep A i i + crossings l i i = 0
    rw [ih]
    by_cases h : i ∈ A <;> simp [sep, ori, h]

lemma energy_le {e : ι → V} {F : Family V} (hm : Mixed F e)
    {n r : ℕ} {l z : List (Finset ι)}
    (hc : ∀ i j, i ≠ j → (r:ℝ)^2 * crossings z i j ≤ (n:ℝ)^2 * crossings l i j)
    (m : ℕ) (x : V) : energy e F r z m x ≤ energy e F n l m x := by
  simp only [energy, testValue, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  apply mul_le_mul_of_nonpos_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : i = j
  · simp [h,crossings_self]
  · exact mul_le_mul_of_nonpos_right (hc i j h) (hm i j h m x)

lemma comparison_step {F : Family V} (hf : Smooth3 F) {e : ι → V}
    (he : trans (∑ i, e i) F = F) (hm : Mixed F e)
    {n r : ℕ} {l z : List (Finset ι)}
    (hc : ∀ i j, i ≠ j → (r:ℝ)^2 * crossings z i j ≤ (n:ℝ)^2 * crossings l i j) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ m x, sweeps (itinerary e r z) F m x ≤
        sweeps (itinerary e n l) F m x + c := by
  let err := fun n l => (sweeps (itinerary e n l) F - F) - energy e F n l
  have hh (p q) : cl (err p q) = 0 := by
    unfold err
    rw [map_sub, cl_sweeps_energy hf he, sub_self]
  have hzero : cl (err r z - err n l) = 0 := by rw [map_sub,hh,hh,sub_zero]
  obtain ⟨c,hc'⟩ := cl_zero.mp hzero
  refine ⟨c, (abs_nonneg _).trans (hc' 0 0), fun m x => ?_⟩
  have hb := (le_abs_self _).trans (hc' m x)
  simp only [err, Pi.sub_apply] at hb
  linarith [energy_le hm hc m x]

theorem regularized_step {F : Family V} (h : Flat F) {e : ι → V}
    (he : trans (∑ i, e i) F = F) (hm : Mixed F e)
    (g : List V) (hg : Full g)
    {n r : ℕ} {l z : List (Finset ι)}
    (hc : ∀ i j, i ≠ j → (r:ℝ)^2 * crossings z i j ≤ (n:ℝ)^2 * crossings l i j) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ m x, sweeps (itinerary e r z) (regularize g F) m x ≤
        sweeps (itinerary e n l) (regularize g F) m x + c :=
  comparison_step (smooth3_regularize hg h) (regularize_trans g _ he)
    (fun i j hij => regularize_nonpos g _ _ (hm i j hij)) hc

end CutBridge

