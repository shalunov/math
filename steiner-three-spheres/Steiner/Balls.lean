module
public import Steiner.Frame
public import Steiner.Equation

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner


/-- Center and radius of a Euclidean ball. -/
@[ext] structure Ball where
  center : V
  radius : ℝ

/-- External contact, expressed in center and radius coordinates. -/
def Ball.contacts (b d : Ball) := ‖b.center - d.center‖ = b.radius + d.radius

lemma Ball.contacts_swap {b d : Ball} : b.contacts d ↔ d.contacts b := by
  unfold Ball.contacts
  rw [norm_sub_rev, add_comm]

namespace Frame
variable (T : Frame)

/-- The supporting normal is a unit vector. The inequality is exactly
containment of the ball in the given half-space. -/
def insideBall (b : Ball) : Prop :=
  0 < b.radius ∧ ∀ k, ⟪T.n k, b.center⟫ + b.radius ≤ 1

def contact (k : I) (b : Ball) : Prop := ⟪T.n k, b.center⟫ + b.radius = 1

def atCorner (i : I) (b : Ball) : Prop :=
  T.insideBall b ∧ ∀ j, j ≠ i → T.contact j b

def corner (i : I) (x : ℝ) : Ball := ⟨x • T.v i, 1-x⟩

def testBall (i : I) := T.corner i (test (T.A i))

def insphere : Ball := ⟨0, 1⟩

theorem center_eq {b : Ball} {i : I} (h : T.atCorner i b) :
    b.center = (1-b.radius) • T.v i := by
  obtain ⟨w, hw, hx⟩ := T.spans b.center
  obtain ⟨z, hz, ho⟩ := T.spans 0
  let d := fun j => w j - b.radius * z j
  have hh : ∀ j : I, j ≠ i → d j = 0 := by
    intro j hj
    have h1 := T.bary hw hx j
    have h2 := T.bary hz ho j
    simp only [inner_zero_right, sub_zero] at h2
    have he := h.2 j hj
    unfold contact at he
    apply (mul_eq_zero.mp (show d j * (1-⟪T.n j, T.v j⟫) = 0 from ?_)).resolve_right
      (sub_pos.mpr (T.inside j)).ne'
    unfold d
    rw [sub_mul, mul_assoc, h1, h2]
    linarith
  have hs : d i = 1-b.radius := by
    have hd : (∑ j, d j) = d i :=
      Finset.sum_eq_single i (fun j _ hj => hh j hj) (by simp)
    rw [← hd]
    unfold d
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hz, mul_one]
  calc
    _ = ∑ j, d j • T.v j := by
      simp only [d, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hx, ho,
        smul_zero, sub_zero]
    _ = d i • T.v i := Finset.sum_eq_single i
      (fun j _ hj => by rw [hh j hj, zero_smul]) (by simp)
    _ = _ := by rw [hs]

theorem corner_iff (i : I) (b : Ball) :
    T.atCorner i b ↔ ∃ x, 0 ≤ x ∧ x < 1 ∧ b = T.corner i x := by
  constructor
  · intro h
    have hl := h.1.1
    have hh := h.1.2 i
    have he := T.center_eq h
    rw [he, real_inner_smul_right] at hh
    refine ⟨1-b.radius, ?_, by linarith, ?_⟩
    · by_contra! hn
      have hm := mul_neg_of_neg_of_pos hn (sub_pos.mpr (T.inside i))
      linarith
    · ext1
      · exact he
      · simp [corner]
  · rintro ⟨x, hx, hx', rfl⟩
    constructor
    · refine ⟨sub_pos.mpr hx', fun k => ?_⟩
      change ⟪T.n k, x • T.v i⟫ + (1-x) ≤ 1
      rw [real_inner_smul_right]
      by_cases e : k = i
      · rw [e]
        nlinarith [mul_nonneg hx (sub_nonneg.mpr (T.inside i).le)]
      rw [T.incident e]; linarith
    · intro j hj
      simp [contact, corner, real_inner_smul_right, T.incident hj]

theorem strict_iff (i : I) (b : Ball) :
    T.atCorner i b ∧ ¬ T.contact i b ↔ ∃ x, UnitOpen x ∧ b = T.corner i x := by
  rw [T.corner_iff]
  constructor
  · rintro ⟨⟨x, hx, h1, rfl⟩, hn⟩
    refine ⟨x, ⟨?_, h1⟩, rfl⟩
    rcases hx.eq_or_lt with h | h
    · exfalso; apply hn; simp [contact, corner, ← h]
    exact h
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1.le, hx.2, rfl⟩, ?_⟩
    simp only [contact, corner, real_inner_smul_right]
    linarith [mul_pos hx.1 (sub_pos.mpr (T.inside i))]

theorem corner_contact {i j : I} {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (T.corner i x).contacts (T.corner j y) ↔ Q (T.A i) (T.A j) (T.c i j) x y = 0 := by
  change ‖x • T.v i - y • T.v j‖ = 1-x + (1-y) ↔ _
  rw [← sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ 1-x+(1-y) by linarith)]
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  unfold Q A c
  constructor <;> intro h <;> linarith only [h]

theorem insphere_test {i : I} {x : ℝ} (hx : UnitOpen x) :
    insphere.contacts (T.corner i x) ↔ x = test (T.A i) := by
  have hp := T.A_gt i
  have hh : T.A i+1 ≠ 0 := by linarith
  simp only [Ball.contacts, insphere, corner, zero_sub, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos hx.1, test, eq_div_iff hh]
  unfold A
  constructor <;> intro h <;> linarith

def δ (i j : I) := gap (T.A i) (T.A j) (T.c i j)

theorem δ_sym (i j : I) : T.δ i j = T.δ j i := by
  unfold δ
  rw [T.c_sym, gap_sym]

theorem δ_pos {i j : I} (hc : T.c i j < 1) : 0 < T.δ i j :=
  gap_pos (T.A_gt _) (T.A_gt _) hc

theorem testBall_contact (i j : I) :
    (T.testBall i).contacts (T.testBall j) ↔ T.δ i j = 0 := by
  have hi := T.A_gt i
  have hj := T.A_gt j
  have hh : (T.A i+1)*(T.A j+1) ≠ 0 := by positivity
  unfold testBall δ
  rw [T.corner_contact (test_open hi).2.le (test_open hj).2.le, Q_test hi hj,
    div_eq_iff hh, zero_mul, mul_eq_zero]
  norm_num

theorem touching_matching {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : (T.testBall i).contacts (T.testBall j)) :
    ¬(T.testBall i).contacts (T.testBall k) := by
  rw [T.testBall_contact] at h ⊢
  have hi : 1 ≤ T.c i j := by
    by_contra! h'
    exact (T.δ_pos h').ne' h
  exact (T.δ_pos (T.matching ij ik jk hi)).ne'

end Frame
end Steiner
