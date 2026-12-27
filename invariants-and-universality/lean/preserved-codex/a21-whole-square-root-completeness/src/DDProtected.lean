import DDLift
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical


variable (T : Trees) (e : Tolerances) {n N : ℕ} {d : ℝ}

def goodCount (N n : ℕ) (d : ℝ) :=
  ∀ (x : Tape Letter) (a : ℤ) (k : Row T n),
    triple x a (twisted T e n k) (widthAt T e n) →
    loss (misses T e N n x k) a (widthAt T e n) ≤ widthAt T e n*d

set_option maxHeartbeats 1100000 in
theorem protected_loss {x : Tape Letter} {a u : ℤ} {b : ℕ} {j : Row T (n+1)}
    {m : Fin (widthAt T e n)} {c : Fin (number T e n)}
    (ih : goodCount T e N n d) (hd : 0 ≤ d)
    (ht : triple x a (twisted T e (n+1) j) (widthAt T e (n+1)))
    (hu : u = cellBase T e a m c + b) (hb : b ≤ widthAt T e n)
    (hr : runAt x u (widthAt T e n) (copiesAt T e n) (cellWord T e j c)) :
    loss (protectedAt u (widthAt T e n) (ticksAt T e n) (guardTicks T e n)
      (misses T e N (n+1) x j)) u (period T e n) ≤
    slots T e n*(copiesAt T e n*(widthAt T e n:ℝ)*d + 3*widthAt T e n) := by
  let q := widthAt T e n
  unfold period ticksAt
  rw [Nat.mul_assoc]
  apply loss_bound
  intro i
  rw [Nat.cast_mul,← mul_assoc]
  apply block_loss _ _ (by have := enough_copies T e n; omega) hd
  intro r
  let t : (DualGauge.actual T e n).Time := finProdFinEquiv (i,0)
  let k := older T e n j (finProdFinEquiv (c,t))
  have hw : (wordAt T e j c i).length = q := size_twisted T e n k
  have hc := block_triple (reindex_run T e hr i) hw r
  have hk := ih x _ k hc
  refine le_trans (loss_mono _ _ _ ?_) hk
  intro p _ _ hp hkp
  exact hp.1 (reaches_up T e hkp (position T e ht hu hb hr hp.2 t))

set_option maxHeartbeats 1100000 in
theorem cell_loss {x : Tape Letter} {a : ℤ} {j : Row T (n+1)}
    (ih : goodCount T e N n d) (hd : 0 ≤ d)
    (ht : triple x a (twisted T e (n+1) j) (widthAt T e (n+1)))
    (m : Fin (widthAt T e n)) (c : Fin (number T e n)) :
    loss (misses T e N (n+1) x j) (cellBase T e a m c) (period T e n) ≤
      period T e n * (d + (allowance n - allowance (n+1))) := by
  let q := widthAt T e n
  let P := misses T e N (n+1) x j
  obtain ⟨b,_,hb,hr⟩ := cell_run T e ht.2.1 m c
  have h₁ := protected_loss T e ih hd ht (m:=m) (c:=c) (b:=b) rfl hb hr
  have h₂ := covered_loss P (cellBase T e a m c+b) q (ticksAt T e n) (guardTicks T e n)
  have h₃ : 2^n ≤ copiesAt T e n := by
    have h := deep T e n
    unfold depth at h
    rw [Nat.le_div_iff_mul_le (by positivity)] at h
    omega
  have h₄ := cell_budget (d:=d) (q:=q) (guard_small T e n) h₃ (slots_pos T e n)
  apply (loss_slide P _ _ b).trans
  apply le_trans (add_le_add (h₂.trans (add_le_add_left h₁ _)) (Nat.cast_le.mpr hb))
  unfold period ticksAt
  rw [Nat.cast_mul,Nat.cast_mul]
  exact h₄

end ToralAbC.Nested.Descent.Shift.Paired
