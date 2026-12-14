module
public import Steiner.Count

@[expose] public section

open scoped RealInnerProductSpace
namespace Steiner.Frame
noncomputable section
variable (T : Frame)

def apart (i j : I) :=
  (T.testBall i).radius + (T.testBall j).radius <
    ‖(T.testBall i).center - (T.testBall j).center‖

def disjointTests : Prop := ∀ ⦃i j : I⦄, i ≠ j → T.apart i j

lemma cornerGap (i j : I) (x y : ℝ) :
    ‖(T.corner i x).center - (T.corner j y).center‖^2 -
      ((T.corner i x).radius + (T.corner j y).radius)^2 =
      Q (T.A i) (T.A j) (T.c i j) x y := by
  change ‖x • T.v i - y • T.v j‖^2 - (1-x + (1-y))^2 = _
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  unfold Q A c; ring

lemma apart_iff (i j : I) : T.apart i j ↔ 0 < T.δ i j := by
  have ha := T.A_gt i
  have hb := T.A_gt j
  have hd : 0 < (T.A i+1)*(T.A j+1) := by positivity
  have hp := add_nonneg (T.strict_pos _ (T.test_strict i)).le (T.strict_pos _ (T.test_strict j)).le
  unfold apart
  rw [← sq_lt_sq₀ hp (norm_nonneg _),← sub_pos]
  unfold testBall
  rw [T.cornerGap,Q_test ha hb,div_pos_iff_of_pos_right hd,
    mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 4)]
  rfl

/-- No two non-disjoint pairs share a vertex. -/
theorem test_matching {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : ¬ T.apart i j) : T.apart i k := by
  rw [T.apart_iff] at h ⊢
  have hi : 1 ≤ T.c i j := le_of_not_gt fun he => h (T.δ_pos he)
  exact T.δ_pos (T.matching ij ik jk hi)

lemma disjoint_counts (h : T.disjointTests) :
    T.h = 0 ∧ Nat.card T.Strict = 4 ∧ Nat.card T.Inclusive = 4 := by
  have he : IsEmpty T.Touch := by
    constructor
    intro p
    have ne : p.val.1 ≠ p.val.2 := (show p.val.1 < p.val.2 from p.property.1).ne
    exact ((T.apart_iff _ _).mp (h ne)).ne' p.property.2
  have hz : T.h = 0 := Nat.card_of_isEmpty
  obtain ⟨_,_,_,hs,hi,_⟩ := T.steiner_count
  rw [hz] at hs hi
  exact ⟨hz,hs,hi⟩

end
end Steiner.Frame
