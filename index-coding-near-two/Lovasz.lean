module

public import CutForms
public import Flat
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.Fintype.BigOperators

/-! Finite-difference cut comparison. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace CutBridge
open Finset
variable {V : Type*} [AddCommGroup V]


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Connectivity (f : Finset ι → ℝ) : Prop where
  empty : f ∅ = 0
  nn : ∀ A, 0 ≤ f A
  sym : ∀ A, f Aᶜ = f A
  subm : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

lemma Connectivity.total {f : Finset ι → ℝ} (h : Connectivity f) : f univ = 0 := by
  simpa using (h.sym ∅).trans h.empty

def basis (i : ι) : ι → ℤ := fun j => if i = j then 1 else 0

lemma coord (A : Finset ι) (j : ι) : disp basis A j = if j ∈ A then 1 else 0 := by
  unfold disp
  rw [Finset.sum_apply]
  simp [basis]

lemma basis_sum (i : ι) : (∑ j, basis j) i = 1 := by
  simpa [disp] using coord univ i

def generators (ι : Type*) [Fintype ι] [DecidableEq ι] := (univ : Finset ι).toList.map basis

lemma basis_full : Full (generators ι) := by
  intro H hh v
  have hv : v = ∑ i, v i • basis i := by
    funext j
    rw [Finset.sum_apply]
    simp [basis]
  rw [hv]
  apply H.sum_mem; intro i _
  exact H.zsmul_mem (hh (basis i) (List.mem_map.mpr ⟨i, by simp, rfl⟩)) _

def lvl (x : ι → ℤ) (t : ℤ) : Finset ι := univ.filter (fun i => t < x i)

@[simp] lemma mem_lvl (x : ι → ℤ) (t : ℤ) (i : ι) : i ∈ lvl x t ↔ t < x i := by simp [lvl]

def extension (f : Finset ι → ℝ) (x : ι → ℤ) : ℝ := ∑ᶠ t : ℤ, f (lvl x t)
def potential (f : Finset ι → ℝ) : Family (ι → ℤ) := fun _ x => extension f x

lemma extension_shift (f : Finset ι → ℝ) (x : ι → ℤ) (z : ℤ) :
    extension f (x + fun _ => z) = extension f x := by
  unfold extension
  let e : ℤ ≃ ℤ := ⟨fun y => y-z,fun y => y+z,fun y => sub_add_cancel y z,fun y => add_sub_cancel_right y z⟩
  refine Eq.trans ?_ (finsum_comp_equiv e (f := fun t => f (lvl x t)))
  apply finsum_congr
  intro t
  congr 1
  ext i
  simp only [mem_lvl, Pi.add_apply]
  change t < x i + z ↔ t-z < x i
  omega

lemma potential_trans (f : Finset ι → ℝ) :
    trans (∑ i, basis i) (potential f) = potential f := by
  have eq : (∑ i : ι, basis i) = fun _ => (1:ℤ) := funext basis_sum
  rw [eq]
  funext m x; exact extension_shift f x 1

def width (x : ι → ℤ) : ℤ := ∑ i, |x i|

lemma width_bound (x : ι → ℤ) (i : ι) : |x i| ≤ width x :=
  Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (mem_univ i)

lemma width_nonneg (x : ι → ℤ) : 0 ≤ width x :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma ext_interval {f : Finset ι → ℝ} (h : Connectivity f) (x : ι → ℤ)
    (k : ℤ) (hk : width x ≤ k) :
    extension f x = ∑ t ∈ Ico (-k) k, f (lvl x t) := by
  apply finsum_eq_sum_of_support_subset
  intro t ht
  change f (lvl x t) ≠ 0 at ht
  rw [mem_coe, mem_Ico]
  constructor
  · by_contra! hs
    have u : lvl x t = univ := by
      ext i; simp only [mem_lvl,mem_univ,iff_true]
      have hu := (abs_le.mp ((width_bound x i).trans hk)).1
      omega
    exact ht (u ▸ h.total)
  · by_contra! hs
    have u : lvl x t = ∅ := by
      ext i; simp only [mem_lvl,notMem_empty,iff_false,not_lt]
      exact (abs_le.mp ((width_bound x i).trans hk)).2.trans hs
    exact ht (u ▸ h.empty)

end CutBridge
