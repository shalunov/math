module

public import Mathlib.Data.Set.Finite.Lemmas
public import Minkowski50.PackKeys
public import Minkowski50.Period

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

lemma first_int (hn : 0 < n) : ∃ z : Vec n, ZVec z ∧ z ≠ 0 := by
  let i : Fin n := ⟨0,hn⟩
  exact ⟨fun _ => 1,fun _ => ⟨1,by simp⟩,fun he => one_ne_zero (congrFun he i)⟩

lemma short_ge (hn : 0 < n) (A : Mat n) {m : ℝ}
    (h : ∀ z : Vec n, ZVec z → z ≠ 0 → m ≤ squared (A *ᵥ z)) : m ≤ short A := by
  obtain ⟨z,hz,hnz⟩ := first_int hn
  refine le_csInf ⟨_,z,hz,hnz,rfl⟩ ?_
  rintro x ⟨y,hy,hy',rfl⟩
  exact h y hy hy'

lemma sq_coord (x : Vec n) (i : Fin n) : |x i| ≤ Real.sqrt (squared x) :=
  Real.le_sqrt_of_sq_le (by
    rw [sq_abs]
    exact Finset.single_le_sum (f:=fun i => x i^2) (fun _ _ => sq_nonneg _) (mem_univ i))

lemma short_finite {A : Mat n} (ha : A.det ≠ 0) (m : ℝ) :
    Set.Finite {z : Vec n | ZVec z ∧ z ≠ 0 ∧ squared (A *ᵥ z) ≤ m} := by
  let b : Fin n → ℝ := fun i => ∑ j, |A⁻¹ i j| * Real.sqrt m
  refine (Set.Finite.pi' (fun i => small_Z (b i))).subset ?_
  rintro z ⟨hz,_,hm⟩ i
  refine ⟨hz i,?_⟩
  have he : z i = ∑ j, A⁻¹ i j * (A *ᵥ z) j := by
    change z i = (A⁻¹ *ᵥ A *ᵥ z) i
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ ha), Matrix.one_mulVec]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((sq_coord _ j).trans (Real.sqrt_le_sqrt hm)) (abs_nonneg _)

lemma shortest (hn : 0 < n) {A : Mat n} (ha : A.det ≠ 0) :
    ∃ z : Vec n, ZVec z ∧ z ≠ 0 ∧ short A = squared (A *ᵥ z) := by
  obtain ⟨b,hb,hb'⟩ := first_int hn
  obtain ⟨z,⟨hz,hz',hm⟩,hl⟩ := Set.exists_min_image _ (fun v => squared (A *ᵥ v))
    (short_finite ha (squared (A *ᵥ b))) ⟨b,hb,hb',le_rfl⟩
  refine ⟨z,hz,hz',le_antisymm (short_le A hz hz') (short_ge hn _ ?_)⟩
  intro y hy hy'
  exact (le_total (squared (A *ᵥ y)) (squared (A *ᵥ b))).elim
    (fun h => hl y ⟨hy,hy',h⟩) hm.trans

lemma short_pos (hn : 0 < n) {A : Mat n} (ha : A.det ≠ 0) : 0 < short A := by
  obtain ⟨z,_,hz,he⟩ := shortest hn ha
  rw [he]
  by_contra! h
  have hu : A *ᵥ z = 0 := by
    ext i
    have hi := sq_coord (A *ᵥ z) i
    rw [Real.sqrt_eq_zero_of_nonpos h] at hi
    exact abs_nonpos_iff.mp hi
  exact hz (((full_sq _).mpr ha) (hu.trans (Matrix.mulVec_zero _).symm))

end Inhomogeneous.Frame
end
