import DGCuts

/-! The terminal digit is unchanged on the entire physical stream.
Only inherited digits need the new two-chart comparison. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
open Decoration
variable (T : Trees) {n : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)
variable {l R R' o t p u : ℕ} {α : ℝ}

theorem last_same (j : B.Out) : readDigit T B j B.lastIx = B.readDigit j B.lastIx := by
  funext z
  let y := finCongr B.columns z
  rw [readDigit,Bank.readDigit,B.ordered,physical,stream]
  let c := y.divNat
  let w := y.modNat
  change B.F.oldCode (B.atom (localRow T B j c) c w) B.lastIx =
    B.F.oldCode (B.atom j c w) B.lastIx
  rw [Bank.atom,Bank.atom,apply_symm_apply,apply_symm_apply]
  exact (B.digit_iff _ _ c B.lastIx).mpr (terminal_select T B j c _) w

def diff (j k : B.Out) (i : B.Ix) :=
  firstGap B j k i ∨ i = B.lastIx ∧
    j (B.lastIx.castLE B.F.grid.wide) ≠ k (B.lastIx.castLE B.F.grid.wide)

theorem prefix_diff {d : ℕ} (h : d ≤ B.F.r+1) (j k : B.Out)
    (hne : trim (h.trans B.F.grid.wide) j ≠ trim (h.trans B.F.grid.wide) k) :
    ∃ i : B.Ix, i.val < d ∧ diff B j k i := by
  let z := min d B.F.r
  have hz : z ≤ B.F.r := min_le_right _ _
  by_cases hr : trim ((hz.trans (Nat.le_succ _)).trans B.F.grid.wide) j =
      trim ((hz.trans (Nat.le_succ _)).trans B.F.grid.wide) k
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hv : ¬ i.val < z := fun hv => hi (congrFun hr (⟨i.val,hv⟩ : Fin z))
    have hh : i.val = B.F.r := by unfold z at hv; omega
    refine ⟨B.lastIx,hh.ge.trans_lt i.isLt,Or.inr ⟨rfl,?_⟩⟩
    have he : i.castLE (h.trans B.F.grid.wide) = B.lastIx.castLE B.F.grid.wide :=
      Fin.ext hh
    unfold trim at hi
    rwa [he] at hi
  · obtain ⟨i,hi,hg⟩ := inherited_gap B hz j k hr
    exact ⟨i,hi.trans_le (min_le_left _ _),Or.inl hg⟩

theorem step (j k : B.Out) (i : B.Ix) (X Y : Replacement.Input n a B.c.val)
    (hR : 2 ≤ R) (hr : 2 ≤ R') (hL : 4*R' ≤ l) (hp : 64 ≤ B.F.grid.p)
    (ha : 0 < α) (ha' : α < 1/7) (hd : diff B j k i)
    (sep : Replacement.Input.Local X Y (readDigit T B j i) (readDigit T B k i) R α)
    (hx : o+t ≤ (twist n a B.c.val l X.w).length)
    (hy : p+u ≤ (twist n a B.c.val l Y.w).length)
    (ht : 40*a.q*(B.period 1*l) ≤ t) (hu : 40*a.q*(B.period 1*l) ≤ u) :
    α*(if i.val < B.F.r then 1-6/(radix n:ℝ) else 7/8)-1/(R:ℝ)-1/(R':ℝ) <
      fbar (crop (twist n a B.c.val l X.w) o t) (crop (twist n a B.c.val l Y.w) p u) := by
  have hl : 2 ≤ l := by omega
  have hP : 0 < B.period 1 := Nat.mul_pos B.npos (B.unitLen_pos (by decide))
  have h₁ := cut_big X (readDigit T B j i) hl hP ht hx
  have h₂ := cut_big Y (readDigit T B k i) hl hP hu hy
  have hm : (if i.val < B.F.r then 1-6/(radix n:ℝ) else 7/8) ≤
      fbar (projection T B j i X l o t) (projection T B k i Y l p u) := by
    rcases hd with h|⟨rfl,h⟩
    · rw [ite_eq_left h.1]
      have hw : B.L ≤ B.period 1 := by
        unfold Bank.period Bank.unitLen
        rw [mul_one]
        exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos s.property s.property)).trans
          (Nat.le_mul_of_pos_left _ B.npos)
      exact projection_distance T B j i X l o t k Y p u hl h
        ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hw)).trans
          (h₁.trans (Nat.le_add_right _ _)))
    · have he : 2 * B.period (l-1) ≤ 5*(B.period 1*(l-1)) := by
        have hq : B.period (l-1) = B.period 1*(l-1) := by unfold Bank.period Bank.unitLen; ring
        rw [hq]; omega
      simp only [projection,last_same] at h₁ h₂ ⊢
      rw [ite_eq_right (show ¬ B.lastIx.val < B.F.r from lt_irrefl _)]
      exact B.central_distance j k _ X Y l o t p u hl hp h (he.trans h₁) (he.trans h₂)
  have hs := Replacement.Input.twist_replace hl hR ha ha' sep hx hy
  have hd' := step_penalty (u:=u) a.pos (by omega : 0 < R') hL (by
    apply le_trans _ ht
    have hb : R' ≤ B.period 1*l :=
      (by omega : R' ≤ l).trans (Nat.le_mul_of_pos_left _ hP)
    linarith [Nat.mul_le_mul_left a.q hb,Nat.zero_le (a.q*R')])
  unfold projection at hm
  unfold Replacement.Input.packet at hs
  linarith [mul_le_mul_of_nonneg_left hm ha.le]

end ToralAbC.Nested.DualGauge
