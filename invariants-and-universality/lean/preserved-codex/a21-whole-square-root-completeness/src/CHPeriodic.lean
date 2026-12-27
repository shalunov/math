import CHDefect

/-! Pay only for the physical subintervals in which a difference is
visible. This avoids a full-crop error larger than the margins. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

variable {A : Type} {u v : List A} {o t p b G W r O : ℕ} {α : ℝ}

theorem anchor_periods (hg : 0 < G) (ho : O ≤ G) (ht : 40*G ≤ t) (o : ℕ) :
    ∃ d N, d+N*G ≤ t ∧ 7*t ≤ 8*(N*G) ∧
      ∀ i : ℕ, ∃ j : ℕ, o+(d+i*G) = j*G+O := by
  let d := (o/G+1)*G+O-o
  have h := Nat.div_add_mod o G
  rw [Nat.mul_comm G] at h
  have h' := Nat.mod_lt o hg
  have h₀ : o+d = (o/G+1)*G+O :=
    Nat.add_sub_of_le (by rw [Nat.succ_mul]; omega)
  have h₁ : d ≤ 2*G := by rw [Nat.succ_mul] at h₀; omega
  have h₂ : 40 ≤ t/G := (Nat.le_div_iff_mul_le hg).mpr ht
  have h₃ := Nat.div_add_mod t G
  rw [Nat.mul_comm G] at h₃
  have h₄ := Nat.mod_lt t hg
  refine ⟨d,t/G-2,?_,?_,fun i => ⟨o/G+1+i,?_⟩⟩
  · rw [Nat.sub_mul]; omega
  · rw [Nat.sub_mul]; omega
  · rw [← add_assoc,h₀,add_mul _ i G]; omega

theorem local_defect (ha : α ≤ 1/8) (hw : 0 < W)
    (hx : o+W ≤ u.length) (hy : p+b ≤ v.length)
    (sep : W ≤ 2*b → α/2 ≤ fbar (crop u o W) (crop v p b)) :
    α/2*W ≤ defect u v o W p b := by
  have hd := (le_abs_self ((W:ℝ)-b)).trans (diff_bound u v o W p b)
  by_cases hr : α ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans
      ((abs_nonneg _).trans (diff_bound u v o W p b))
  by_cases h : W ≤ 2*b
  · have ht := sep h
    rw [fbar_defect hx hy hw,le_div_iff₀ (by positivity)] at ht
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by linarith)).trans ht
  have hh : (2:ℝ)*b < W := by exact_mod_cast not_le.mp h
  linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) W)]

theorem periodic_distance (ha : 0 < α) (ha' : α ≤ 1/8)
    (hg : 0 < G) (hw : 0 < W) (hw' : W ≤ G) (ho : O ≤ G) (hr : 1 ≤ r)
    (share : 7*G ≤ 8*(r*W)) (ht : 40*G ≤ t)
    (hx : o+t ≤ u.length) (hy : p+b ≤ v.length)
    (sep : ∀ j, j*G+O+W ≤ u.length → ∀ q k, q+k ≤ v.length → W ≤ 2*k →
      α/2 ≤ fbar (crop u (j*G+O) W) (crop v q k)) :
    α/(8*r) ≤ fbar (crop u o t) (crop v p b) := by
  have ht' : 0 < t := by omega
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  rw [fbar_defect hx hy ht',div_le_div_iff₀ (by positivity) (by positivity)]
  by_cases hb : b ≤ 2*t
  · obtain ⟨d,N,hfit,hN,hj⟩ := anchor_periods hg ho ht o
    have hh := period_defects (β:=α/2*W) hx hy hw' hfit (by
      intro i hi q k hv
      obtain ⟨j,h⟩ := hj i
      have he : o+(d+i*G)+W ≤ u.length := by
        have := Nat.mul_le_mul_right G hi
        rw [Nat.succ_mul] at this
        omega
      rw [h] at he ⊢
      exact local_defect ha' hw he hv (sep j he q k hv))
    have hl : 49*t ≤ 64*(N*(r*W)) := by
      linarith [Nat.mul_le_mul_left N share]
    have hl' : (49:ℝ)*t ≤ 64*(N*((r:ℝ)*W)) := by exact_mod_cast hl
    have hb' : (b:ℝ) ≤ 2*t := by exact_mod_cast hb
    linarith [mul_le_mul_of_nonneg_left hl' ha.le,
      mul_le_mul_of_nonneg_left hb' ha.le,
      mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) r),
      mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) t)]
  · have hd := (neg_le_abs ((t:ℝ)-b)).trans (diff_bound u v o t p b)
    have hb' : (2:ℝ)*t < b := by exact_mod_cast not_le.mp hb
    have hv : 0 ≤ defect u v o t p b := by linarith [Nat.cast_nonneg (α:=ℝ) t]
    linarith [mul_le_mul_of_nonneg_left hr' hv,
      mul_le_mul_of_nonneg_right ha' (show 0 ≤ (t:ℝ)+b by positivity),
      Nat.cast_nonneg (α:=ℝ) t]

end ToralAbC.Nested.Channel
