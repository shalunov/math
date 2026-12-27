import CHSeparation

/-! Last-step estimates on every independently displaced crop
containing the length of one full turn. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
open Decoration

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)
variable {l R R' o t p u : ℕ} {α : ℝ}

theorem turn_width (l : ℕ) (hw : 40 ≤ B.F.grid.J)
    (h : B.k*l*a.q ≤ t) : 40*a.q*(B.period 1*l) ≤ t := by
  have hh : B.k = B.F.grid.J*B.period 1 := by simpa using B.period_scale 1
  rw [hh] at h
  linarith [Nat.mul_le_mul_right (B.period 1*l*a.q) hw]

theorem turn_pass (j k : B.Out) (i : B.Ix) (X Y : Replacement.Input n a B.c.val)
    (hR : 2 ≤ R) (hr : 2 ≤ R') (hL : 4*R' ≤ l) (hw : 40 ≤ B.F.grid.J)
    (hp : 64 ≤ B.F.grid.p)
    (ha : 0 < α) (ha' : α < 1/7)
    (hd : j (i.castLE B.F.grid.wide) ≠ k (i.castLE B.F.grid.wide))
    (sep : Replacement.Input.Local X Y (B.readDigit j i) (B.readDigit k i) R α)
    (hx : o+t ≤ (twist n a B.c.val l X.w).length)
    (hy : p+u ≤ (twist n a B.c.val l Y.w).length)
    (ht : B.k*l*a.q ≤ t) (hu : B.k*l*a.q ≤ u) :
    α*(if i.val < B.F.r then 1-6/(radix n:ℝ) else 7/8)-1/(R:ℝ)-1/(R':ℝ) <
      fbar (crop (twist n a B.c.val l X.w) o t) (crop (twist n a B.c.val l Y.w) p u) := by
  have hl : 2 ≤ l := by omega
  have hP : 0 < B.period 1 := Nat.mul_pos B.npos (B.unitLen_pos (by decide))
  have h₁ := cut_big X (B.readDigit j i) hl hP (B.turn_width l hw ht) hx
  have h₂ := cut_big Y (B.readDigit k i) hl hP (B.turn_width l hw hu) hy
  have he : 2 * B.period (l-1) ≤ 5*(B.period 1*(l-1)) := by
    have hq : B.period (l-1) = B.period 1*(l-1) := by unfold period unitLen; ring
    rw [hq]; omega
  have hm : (if i.val < B.F.r then 1-6/(radix n:ℝ) else 7/8) ≤
      fbar (B.cutProjection j i X l o t) (B.cutProjection k i Y l p u) := by
    split
    · rename_i hi
      have hw' : B.L ≤ B.period 1 := by
        unfold period unitLen
        rw [mul_one]
        exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos s.property s.property)).trans
          (Nat.le_mul_of_pos_left _ B.npos)
      apply B.cut_distance j i X l o t k Y p u hl
      · intro d f
        rw [B.selected_inherited _ _ _ hi,B.selected_inherited _ _ _ hi]
        exact hd
      · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hw')).trans
          (h₁.trans (Nat.le_add_right _ _))
    · exact B.central_distance j k i X Y l o t p u hl hp hd (he.trans h₁) (he.trans h₂)
  have hs := Replacement.Input.twist_replace hl hR ha ha' sep hx hy
  have hd' := step_penalty (u:=u) a.pos (by omega : 0 < R') hL (by
    apply le_trans _ (B.turn_width l hw ht)
    have hb : R' ≤ B.period 1*l :=
      (by omega : R' ≤ l).trans (Nat.le_mul_of_pos_left _ hP)
    linarith [Nat.mul_le_mul_left a.q hb,Nat.zero_le (a.q*R')])
  unfold cutProjection at hm
  unfold Replacement.Input.packet at hs
  linarith [mul_le_mul_of_nonneg_left hm ha.le]

end Bank

end ToralAbC.Nested.Channel
