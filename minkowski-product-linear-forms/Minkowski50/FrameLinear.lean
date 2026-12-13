module

public import Minkowski50.Wedge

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

/-- Column independence; an ambient change of basis need not be integral. -/
def Full (X : Matrix I J ℝ) := Function.Injective X.mulVec
def Over (X : Matrix I J ℝ) (Y : Matrix I K ℝ) := ∃ C : Matrix J K ℝ, Y = X*C
def Z (X : Matrix I J ℝ) := ∀ i j, ∃ z : ℤ, X i j = z

lemma full_iff (X : Matrix I J ℝ) : Full X ↔ X.rank = Fintype.card J := by
  unfold Full
  rw [Matrix.mulVec_injective_iff,linearIndependent_iff_card_eq_finrank_span,
    Matrix.rank_eq_finrank_span_cols,eq_comm]
  rfl

lemma full_sq (X : Matrix I I ℝ) : Full X ↔ X.det ≠ 0 := by
  rw [Full,Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

lemma full_pos (X : Matrix I J ℝ) : Full X ↔ 0 < vol X := by
  have h : Full X ↔ Full (Xᵀ*X) := by
    rw [full_iff,full_iff,Matrix.rank_transpose_mul_self]
  rw [h,full_sq]
  exact ⟨fun h => (vol_nn X).lt_of_ne (Ne.symm h),fun h => h.ne'⟩

lemma Full.size {X : Matrix I J ℝ} (h : Full X) : Fintype.card J ≤ Fintype.card I := by
  rw [← (full_iff X).mp h]
  exact X.rank_le_card_height

lemma Full.mul {X : Matrix I J ℝ} {Y : Matrix J K ℝ} (h : Full X) (h' : Full Y) :
    Full (X*Y) := by
  intro u v he
  rw [← mulVec_mulVec,← mulVec_mulVec] at he
  exact h' (h he)

lemma Full.right {X : Matrix I J ℝ} {Y : Matrix J K ℝ} (h : Full (X*Y)) : Full Y := by
  intro u v he
  apply h
  rw [← mulVec_mulVec,← mulVec_mulVec,he]

lemma Full.has_minor {X : Matrix I J ℝ} (h : Full X) : ∃ g, minor X g ≠ 0 :=
  (vol_pos_iff X).mp ((full_pos X).mp h)

lemma Full.col {X : Matrix I J ℝ} (h : Full X) : LinearIndependent ℝ X.col :=
  Matrix.mulVec_injective_iff.mp h

lemma minor_injective {X : Matrix I J ℝ} {h : J → I} (hh : minor X h ≠ 0) :
    Function.Injective h := by
  intro i j he
  by_contra hn
  exact hh (Matrix.det_zero_of_row_eq hn (by ext k; simp [he]))

lemma Over.trans {X : Matrix I J ℝ} {Y : Matrix I K ℝ} {U : Matrix I L ℝ}
    (h : Over X Y) (h' : Over Y U) : Over X U := by
  obtain ⟨C,rfl⟩ := h
  obtain ⟨D,rfl⟩ := h'
  exact ⟨C*D,Matrix.mul_assoc _ _ _⟩

lemma Over.left {X : Matrix I J ℝ} {Y : Matrix I K ℝ} (h : Over X Y) (A : Matrix L I ℝ) :
    Over (A*X) (A*Y) := by
  obtain ⟨C,rfl⟩ := h
  exact ⟨C,(Matrix.mul_assoc _ _ _).symm⟩

lemma Over.pull_minor {X : Matrix I J ℝ} {Y : Matrix I K ℝ}
    (h : Over X Y) (hy : Full Y) {f : J → I} (hf : minor X f ≠ 0) :
    ∃ g : K → I, minor Y g ≠ 0 ∧ Set.range g ⊆ Set.range f := by
  obtain ⟨C,rfl⟩ := h
  have hc : Full ((X*C).submatrix f id) := by
    rw [Matrix.submatrix_mul X C f id id Function.bijective_id,Matrix.submatrix_id_id]
    exact ((full_sq _).mpr hf).mul hy.right
  obtain ⟨g,hg⟩ := hc.has_minor
  exact ⟨f ∘ g,hg,Set.range_comp_subset_range _ _⟩

lemma Z.mul {X : Matrix I J ℝ} {Y : Matrix J K ℝ} (hx : Z X) (hy : Z Y) : Z (X*Y) := by
  intro i k
  choose a ha using hx i
  choose b hb using fun j => hy j k
  exact ⟨∑ j, a j*b j, by simp [Matrix.mul_apply,ha,hb]⟩

lemma Z.one : Z (1 : Matrix I I ℝ) := by
  intro i j
  change ∃ z : ℤ, (1 : Matrix I I ℝ) i j = z
  rw [Matrix.one_apply]
  by_cases h : i=j
  · exact ⟨1,by simp [h]⟩
  · exact ⟨0,by simp [h]⟩

lemma Z.det {X : Matrix I I ℝ} (h : Z X) : ∃ z : ℤ, X.det = z := by
  choose f hf using h
  refine ⟨(Matrix.of f).det,?_⟩
  simp [Matrix.det_apply',hf]

lemma Z.det_ge {X : Matrix I I ℝ} (h : Z X) (hf : Full X) : 1 ≤ X.det^2 := by
  obtain ⟨a,ha⟩ := h.det
  have hn := (full_sq X).mp hf
  rw [ha] at hn ⊢
  have hh : a ≠ 0 := by exact_mod_cast hn
  have ht : (1:ℤ) ≤ a^2 := by nlinarith [sq_pos_of_ne_zero hh]
  exact_mod_cast ht

end Inhomogeneous.Frame
end
