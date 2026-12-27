import CHCentral

/-! Birth of a quotient level from a genuine all-row bound one
level earlier. No separation is required between identical rows. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
open Decoration

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

theorem period_scale (l : ℕ) : B.k*l = B.F.grid.J*B.period l := by
  rw [B.k_formula]
  unfold period unitLen unit Stage.N
  simp only [Nat.mul_assoc]

theorem center_transfer {R R' l : ℕ} {α : ℝ} (j k : B.Out) (i : B.Ix)
    (X Y : Replacement.Input n a B.c.val)
    (hR : 2 ≤ R) (hr : 1 ≤ R') (hL : 4*R' ≤ l)
    (hw : 40*R' ≤ B.F.grid.J) (hp : 64 ≤ B.F.grid.p)
    (ha : 0 < α) (ha' : α < 1/7)
    (hd : j (i.castLE B.F.grid.wide) ≠ k (i.castLE B.F.grid.wide))
    (sep : Replacement.Input.Local X Y (B.readDigit j i) (B.readDigit k i) R α) :
    Replacement.Apart (B.k*l*a.q*a.q) R' (α*(7/8)-1/(R:ℝ)-1/(R':ℝ))
      (twist n a B.c.val l X.w) (twist n a B.c.val l Y.w) := by
  intro o t p u h h' ht hu
  have hl : 2 ≤ l := by omega
  have hh : B.k = B.F.grid.J*B.period 1 := by simpa using B.period_scale 1
  have hP : 0 < B.period 1 := Nat.mul_pos B.npos (B.unitLen_pos (by decide))
  rw [hh] at ht hu
  have hx := width_guard a.pos hr hw ht
  have hy := width_guard a.pos hr hw hu
  have he : 2 * B.period (l-1) ≤ 5*(B.period 1*(l-1)) := by
    have hq : B.period (l-1) = B.period 1*(l-1) := by unfold period unitLen; ring
    rw [hq]; omega
  have h₁ := he.trans (cut_big X (B.readDigit j i) hl hP hx h)
  have h₂ := he.trans (cut_big Y (B.readDigit k i) hl hP hy h')
  have h₃ := B.central_distance j k i X Y l o t p u hl hp hd h₁ h₂
  have h₄ := Replacement.Input.twist_replace hl hR ha ha' sep h h'
  have h₅ := step_penalty (u:=u) a.pos hr hL (by
    apply le_trans _ hx
    have hb : R' ≤ B.period 1*l :=
      (by omega : R' ≤ l).trans (Nat.le_mul_of_pos_left _ hP)
    linarith [Nat.mul_le_mul_left a.q hb,Nat.zero_le (a.q*R')])
  unfold cutProjection at h₃
  unfold Replacement.Input.packet at h₄
  linarith [mul_le_mul_of_nonneg_left h₃ ha.le]

end Bank

variable (T : Trees) (e : Tolerances) {n t : ℕ} {α : ℝ}

theorem R_large (n : ℕ) : 128 ≤ Scale.R n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [Scale.R_eq]
    have : 1 ≤ Scale.p (n+1)*Scale.debt (n+1) :=
      Nat.mul_pos (Scale.p_pos _) (Scale.debt_pos _)
    linarith

theorem group_number (n : ℕ) : 40*Scale.R (n+1) ≤ (bank T e n).F.grid.J := by
  have h : 40*Scale.R (n+1) ≤ (config T n).groups.val := by
    nlinarith [groups_large T n,R_large (n+1)]
  exact h.trans (Nat.le_mul_of_pos_left _ Stage.blocks_pos)

theorem prime_floor (n : ℕ) : 64 ≤ Scale.p (n+1) := by
  have := Scale.p_bound n
  have := R_large n
  omega

def allRows (n : ℕ) (α : ℝ) :=
  ∀ j k : Row T n, j ≠ k →
    Replacement.Apart (θ T e n).q (Scale.R n) α (decorated T e n j) (decorated T e n k)

theorem center_step (ht : t ≤ Variable.rank T n + 1) (ht' : t ≤ Variable.rank T (n+1))
    (ha : 0 < α) (ha' : α < 1/7) (hs : allRows T e n α) :
    distinctAt T e ht' (α*(7/8)-1/(Scale.R n:ℝ)-1/(Scale.R (n+1):ℝ)) := by
  intro j k hd
  rw [ne_eq,← (expose T ht').injective.eq_iff,expose_row,expose_row] at hd
  obtain ⟨d,hne⟩ := Function.ne_iff.mp hd
  let B := bank T e n
  let i : B.Ix := d.castLE ht
  have H := B.center_transfer (code T (n+1) j) (code T (n+1) k) i
    (packets T e n j) (packets T e n k) (guard_R n) (Scale.R_pos (n+1))
    (guard_reps T e n) (group_number T e n) (prime_floor n) ha ha' hne (by
      intro x y hxy
      apply hs (sourceRow T e n j x) (sourceRow T e n k y)
      intro he
      apply hxy
      rw [source_formula,source_formula] at he
      exact congrArg (fun z => B.F.oldCode z i) ((backRow T e n).injective he))
  rw [denom,packet_twist,packet_twist]
  exact H

end ToralAbC.Nested.Channel
