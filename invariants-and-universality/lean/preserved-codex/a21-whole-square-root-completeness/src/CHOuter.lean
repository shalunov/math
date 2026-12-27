import CHBand

/-! A pair distinguished only by the terminal digit. Each effective
margin band pays its own replacement loss. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
open Decoration
namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)
variable {l R R' : ℕ} {α : ℝ}

theorem band_transfer (j k : B.Out) (i : B.Ix) (X Y : Replacement.Input n a B.c.val)
    (hR : 2 ≤ R) (hr : 1 ≤ R') (hL : 4*R' ≤ l) (hp : 64 ≤ B.F.grid.p)
    (ha : 0 < α) (ha' : α ≤ 1/8) (hloss : 1/(R:ℝ)+1/(R':ℝ) ≤ α/4)
    (hd : ∀ d f, ¬B.F.grid.middle (B.block d) → B.select j d i ≠ B.select k f i)
    (sep : Replacement.Input.Local X Y (B.readDigit j i) (B.readDigit k i) R α)
    (r p u : ℕ)
    (hx : B.beginAt r*(l*a.q)+B.band l ≤ (twist n a B.c.val l X.w).length)
    (hy : p+u ≤ (twist n a B.c.val l Y.w).length) :
    α/2 ≤ fbar (crop (twist n a B.c.val l X.w) (B.beginAt r*(l*a.q)) (B.band l))
      (crop (twist n a B.c.val l Y.w) p u) := by
  have hl : 2 ≤ l := by omega
  have h₁ := B.band_distance j k i X Y hl hp hd r p u hx
  have h₂ := Replacement.Input.twist_replace hl hR ha (by linarith) sep hx hy
  have h₃ := step_penalty (u:=u) a.pos hr hL (by
    apply le_trans _ (B.band_guard hl hp)
    have hb : R' ≤ B.L*l :=
      (by omega : R' ≤ l).trans (Nat.le_mul_of_pos_left _ B.Lpos)
    linarith [Nat.mul_le_mul_left a.q hb,Nat.zero_le (a.q*R')])
  unfold cutProjection at h₁
  unfold Replacement.Input.packet at h₂
  linarith [mul_le_mul_of_nonneg_left h₁ ha.le]

theorem band_share (hl : 8 ≤ l) :
    7*(B.period 1*(l*a.q)) ≤ 8*(B.F.grid.p*B.band l) := by
  have he : 7*l ≤ 8*(l-1) := by omega
  rw [B.period_eq,band]
  linarith [Nat.mul_le_mul_right (B.F.grid.p*(2*B.edgeLen 1)*a.q) he]

theorem band_fits (l : ℕ) : B.band l ≤ B.period 1*(l*a.q) := by
  rw [band,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (B.edge_le 1) (Nat.sub_le _ _))

theorem margin_transfer (j k : B.Out) (i : B.Ix) (X Y : Replacement.Input n a B.c.val)
    (hR : 2 ≤ R) (hr : 2 ≤ R') (hL : 4*R' ≤ l) (hw : 40*R' ≤ B.F.grid.J)
    (hp : 64 ≤ B.F.grid.p)
    (ha : 0 < α) (ha' : α ≤ 1/8) (hloss : 1/(R:ℝ)+1/(R':ℝ) ≤ α/4)
    (hd : ∀ d f, ¬B.F.grid.middle (B.block d) → B.select j d i ≠ B.select k f i)
    (sep : Replacement.Input.Local X Y (B.readDigit j i) (B.readDigit k i) R α) :
    Replacement.Apart (B.k*l*a.q*a.q) R' (α/(8*B.F.grid.p))
      (twist n a B.c.val l X.w) (twist n a B.c.val l Y.w) := by
  intro o t p u h h' ht _
  have hh : B.k = B.F.grid.J*B.period 1 := by simpa using B.period_scale 1
  rw [hh] at ht
  have hx := width_guard a.pos (by omega : 0 < R') hw ht
  have hg : 0 < B.period 1 := Nat.mul_pos B.npos (B.unitLen_pos (by decide))
  have hl : 8 ≤ l := by omega
  have hw' : 0 < B.band l := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by decide) a.pos) (Nat.mul_pos B.Lpos (by omega)))
    (B.band_guard (by omega) hp)
  have ho : (B.period 1-B.edgeLen 1)*(l*a.q) ≤ B.period 1*(l*a.q) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  refine periodic_distance ha ha' (Nat.mul_pos hg (Nat.mul_pos (by omega) a.pos)) hw'
    (B.band_fits l) ho (by omega) (B.band_share hl) (by linarith) h h' ?_
  intro r hfit q b hb _
  have he : r*(B.period 1*(l*a.q))+(B.period 1-B.edgeLen 1)*(l*a.q) =
      B.beginAt r*(l*a.q) := by unfold beginAt; ring
  rw [he] at hfit ⊢
  exact B.band_transfer j k i X Y hR (by omega) hL hp ha ha' hloss hd sep r q b hfit hb

end Bank

end ToralAbC.Nested.Channel
