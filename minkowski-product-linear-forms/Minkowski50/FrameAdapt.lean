module

public import Minkowski50.FrameTail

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

abbrev Head (T : Finset J) := {j : J // j ∈ T}
abbrev Tail (T : Finset J) := {j : J // j ∉ T}
def first (T : Finset J) (M : Matrix I J ℝ) : Matrix I (Head T) ℝ :=
  M.submatrix id Subtype.val
def last (T : Finset J) (M : Matrix I J ℝ) : Matrix I (Tail T) ℝ :=
  M.submatrix id Subtype.val

lemma head_plus_tail (T : Finset J) :
    Fintype.card (Head T) + Fintype.card (Tail T) = Fintype.card J := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl (fun j => j ∈ T))

lemma partition_cols (T : Finset J) (M : Matrix I J ℝ) :
    Matrix.fromCols (first T M) (last T M) = M.submatrix id (Equiv.sumCompl (fun j => j ∈ T)) := by
  ext i j
  cases j <;> rfl

lemma adapt (X : Matrix I J ℝ) (Y : Matrix I K ℝ) (hx : Z X) (hy : Z Y)
    (hfy : Full Y) (hne : ¬ Over Y X) :
    ∃ (B : Module.Basis J ℤ (J → ℤ)) (T : Finset J),
      Over Y (X*first T (bmat B)) ∧ Full (Y.fromCols (X*last T (bmat B))) ∧
        Fintype.card (Head T) < Fintype.card J := by
  let M := (LinearMap.range Y.mulVecLin).comap X.mulVecLin
  obtain ⟨r,B⟩ := (coeff M).smithNormalForm (Pi.basisFun ℤ J)
  let T := Finset.univ.image B.f
  have ht (j : J) : j ∈ T ↔ j ∈ Set.range B.f := by simp [T,Set.mem_range]
  refine ⟨B.bM,T,?_,?_,?_⟩
  · apply over_of_cols
    intro j
    exact bmat_head B ((ht j.val).mp j.property)
  · by_contra h0
    have hz := hy.join (hx.mul ((bmat_z B.bM).cut id (Subtype.val : Tail T → J)))
    obtain ⟨z,hn,hz'⟩ := integral_null hz h0
    rw [Matrix.fromCols_mulVec,← Matrix.mulVec_mulVec] at hz'
    have he : (bmat B.bM).submatrix id (Subtype.val : Tail T → J) *ᵥ liftZ (z ∘ Sum.inr) ∈ M := by
      refine ⟨-liftZ (z ∘ Sum.inl), ?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_neg]
      exact (neg_eq_of_add_eq_zero_right hz')
    have hzt := bmat_tail B Subtype.val Subtype.val_injective
      (fun j => mt (ht j.val).mpr j.property) (z ∘ Sum.inr) he
    have hzt' : liftZ z ∘ Sum.inr = 0 := by
      change liftZ (z ∘ Sum.inr) = 0
      rw [hzt,liftZ_zero]
    rw [hzt',Matrix.mulVec_zero,Matrix.mulVec_zero,add_zero] at hz'
    have hzf : z ∘ Sum.inl = 0 :=
      liftZ_inj (hfy (hz'.trans (by rw [liftZ_zero,Matrix.mulVec_zero])))
    apply hn
    ext j
    cases j with
    | inl j => exact congrFun hzf j
    | inr j => exact congrFun hzt j
  · by_contra! hcard
    have hu : T = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by simpa [Head] using hcard)
    have hov : Over Y (X*bmat B.bM) := by
      apply over_of_cols
      intro j
      exact bmat_head B ((ht j).mp (by rw [hu]; exact mem_univ j))
    have hdet := bmat_unit B.bM
    have hne' : (bmat B.bM).det ≠ 0 := by intro h; simp [h] at hdet
    exact hne (hov.trans ⟨(bmat B.bM)⁻¹,by rw [Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hne'), Matrix.mul_one]⟩)

end Inhomogeneous.Frame
end
