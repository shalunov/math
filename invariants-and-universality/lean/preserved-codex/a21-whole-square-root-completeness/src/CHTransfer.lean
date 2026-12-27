import CHBudget

/-! Physical transfer for a differing coordinate at all pairs of
positions. The exact lower-bound hypothesis concerns only old names. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
open Decoration
namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

variable {R R' l : ℕ} {α : ℝ}

theorem transfer (j k : B.Out) (i : B.Ix) (X Y : Replacement.Input n a B.c.val)
    (hR : 2 ≤ R) (hr : 1 ≤ R') (hL : 4*R' ≤ l) (hw : 40*R' ≤ B.cells)
    (ha : 0 < α) (ha' : α < 1/7)
    (hd : ∀ d f, B.select j d i ≠ B.select k f i)
    (sep : Replacement.Input.Local X Y (B.readDigit j i) (B.readDigit k i) R α) :
    Replacement.Apart (B.k*l*a.q*a.q) R'
      (α*(1-6/(radix n:ℝ))-1/(R:ℝ)-1/(R':ℝ))
      (twist n a B.c.val l X.w) (twist n a B.c.val l Y.w) := by
  intro o t p u h h' ht hu
  have hl : 2 ≤ l := by omega
  rw [B.columns] at ht hu
  have hx := width_guard a.pos hr hw ht
  have hy := width_guard a.pos hr hw hu
  have h₁ := cut_big X (B.readDigit j i) hl B.Lpos hx h
  have h₂ := B.cut_distance j i X l o t k Y p u hl hd (h₁.trans (Nat.le_add_right _ _))
  have h₃ := Replacement.Input.twist_replace hl hR ha ha' sep h h'
  have h₄ := step_penalty (u:=u) a.pos hr hL (by
    apply le_trans _ hx
    have hb : R' ≤ B.L*l :=
      (by omega : R' ≤ l).trans (Nat.le_mul_of_pos_left _ B.Lpos)
    linarith [Nat.mul_le_mul_left a.q hb,Nat.zero_le (a.q*R')])
  unfold cutProjection at h₂
  unfold Replacement.Input.packet at h₃
  linarith [mul_le_mul_of_nonneg_left h₂ ha.le]

end Bank

variable (T : Trees) (e : Tolerances) (n : ℕ)

def packets (j : Row T (n+1)) :
    Replacement.Input n (θ T e n) (bank T e n).c.val :=
  ⟨fun z => decorated T e n (sourceRow T e n j z),fun _ => decorated_size T e n _⟩

theorem packet_twist (j : Row T (n+1)) :
    decorated T e (n+1) j = twist n (θ T e n) (bank T e n).c.val (reps T e n)
      (packets T e n j).w := by rw [decorated]; rfl

theorem enough_cells : 40*Scale.R (n+1) ≤ (bank T e n).cells := by
  let B := bank T e n
  have hg : 2*Scale.R (n+1)^2 < B.F.groups.val := groups_large T n
  have hq := Scale.debt_pos (n+1)
  have ht := Scale.p_large (n+1)
  have hr : 20 ≤ Scale.R (n+1) := by
    rw [Scale.R_eq]
    have := Nat.mul_le_mul ht hq
    linarith
  exact (show 40*Scale.R (n+1) ≤ B.F.groups.val by nlinarith).trans
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos B.npos
      (Nat.mul_pos (H T e n).property (H T e n).property))).trans
      (Nat.le_mul_of_pos_left _ Stage.blocks_pos))

theorem guard_reps : 4*Scale.R (n+1) ≤ reps T e n := by
  have hp := Scale.p_bound (n+1)
  have hr := (Scale.separation_parameters (n+1)).2.1
  have hd : 1 ≤ Scale.debt (n+1) := Scale.debt_pos _
  have h : Scale.R (n+1) ≤ Scale.R (n+2) := by
    linarith [Nat.le_mul_of_pos_right (40*Scale.p (n+2)) hd]
  exact le_trans (by nlinarith) (repeats T e n)

theorem guard_R : 2 ≤ Scale.R n := by
  have := Scale.R_bound n
  have := Scale.debt_pos n
  omega

theorem step_debt {α : ℝ} (ha : 0 < α) (ha' : α < 1/7) :
    α-2/(Scale.R n:ℝ)-1/(Scale.R (n+1):ℝ) ≤
    α*(1-6/(radix n:ℝ))-1/(Scale.R n:ℝ)-1/(Scale.R (n+1):ℝ) := by
  have hr : (0:ℝ) < Scale.R n := by exact_mod_cast Scale.R_pos _
  have hr' : (0:ℝ) < radix n := by exact_mod_cast (by decide : 0 < 4096).trans_le (big n)
  have hc : (6:ℝ)*Scale.R n ≤ radix n := by exact_mod_cast rate_floor n
  have hv : (6:ℝ)/radix n ≤ 1/(Scale.R n:ℝ) := by
    rw [div_le_div_iff₀ hr' hr]
    linarith
  have he := mul_le_of_le_one_right (show 0 ≤ (6:ℝ)/radix n by positivity)
    (by linarith : α ≤ 1)
  linarith [show (2:ℝ)/Scale.R n = 2*(1/Scale.R n) by ring]

end ToralAbC.Nested.Channel
