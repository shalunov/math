import DDHitScore

/-! The geometric receiver. A pair of displaced cells with sufficiently
small letter error gives the full rank test for every inherited digit. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances) {n t : ℕ}

abbrev widthAt (n : ℕ) := (DualGauge.angleAt T e n).q
abbrev copiesAt (n : ℕ) := DualGauge.copies T e n
abbrev ticksAt (n : ℕ) := slots T e n * copiesAt T e n

def wordAt (j : Row T (n+1)) (c : (DualGauge.actual T e n).Cell)
    (i : Fin (slots T e n)) :=
  cellWord T e j c (finProdFinEquiv (i,0))

theorem reindex_run {x : Tape Letter} {u : ℤ}
    {j : Row T (n+1)} {c : (DualGauge.actual T e n).Cell}
    (hx : runAt x u (widthAt T e n) (copiesAt T e n) (cellWord T e j c)) :
    runAt x u (widthAt T e n) (copiesAt T e n) (wordAt T e j c) := by
  intro i
  have he := hx (finProdFinEquiv (i,0))
  simp only [finProdFinEquiv_apply_val,Fin.val_zero,one_mul,zero_add] at he
  exact he

theorem enough_copies (n : ℕ) : 96 ≤ copiesAt T e n := by
  have := many_copies T e n
  have := R_large (n+1)
  unfold copiesAt
  omega

def substantial (M : ℕ) (K : ℤ) := (M:ℤ) ≤ 2*K+12 ∧ 2*K ≤ 3*(M:ℤ)+10

set_option maxHeartbeats 1600000 in
theorem cell_score {δ : ℝ} {x y : Tape Letter} {C : Code Letter} {u v : ℤ}
    (hd : 0 < δ) (hu : unambiguous T e t δ)
    (hn : max 2 (born T (t+1)) ≤ n) (h : t+1 ≤ Variable.rank T n)
    (hs : short C (widthAt T e n))
    (j k : Row T (n+1)) (c d : (DualGauge.actual T e n).Cell)
    (hx : runAt x u (widthAt T e n) (copiesAt T e n) (cellWord T e j c))
    (hy : runAt y v (widthAt T e n) (copiesAt T e n) (cellWord T e k d))
    (hk : substantial (ticksAt T e n) (pivot (widthAt T e n) u v))
    (he : 12*expense C x y u (widthAt T e n) (ticksAt T e n) ≤
      (ticksAt T e n:ℝ)*(widthAt T e n*δ))
    (i : Fin (t+1)) :
    Dual.localScore T (DualGauge.actual T e n) (code T (n+1) j) (code T (n+1) k)
      c (i.castLE (h.trans (Nat.le_succ _))) (fun _ b => b.divNat = d) := by
  let q := widthAt T e n
  let l := copiesAt T e n
  let K := pivot q u v
  have hq : 0 < q := (DualGauge.angleAt T e n).pos
  have hN : 0 < slots T e n := Nat.pow_pos (by have := big n; omega)
  have hl := enough_copies T e n
  have hD := core_size hN hl hk.1 hk.2
  have hE := retain hq hd _ hD he
  have hz : 0 < slots T e n * copiesAt T e n := Nat.mul_pos hN (by omega)
  have hE' := lt_of_le_of_lt (Nat.mul_le_mul_left 2 hE)
    (show 2*(4*_) < _ from by
      rw [← mul_assoc,mul_comm (2*4)]
      apply Nat.mul_lt_mul_of_pos_left (show 2*4 < radix n by have := big n; omega)
      omega)
  apply score_of_hits T e (C:=C) (δ:=δ) (K:=K) h i j k c d _ (by omega) hE'
  · intro a ha
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
  · intro a _
    exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (d,_))
  intro a ha
  obtain ⟨ht,hg⟩ := Finset.mem_filter.mp ha
  have hw (r : Row T (n+1)) (s : (DualGauge.actual T e n).Cell)
      (b : Fin (slots T e n)) : (wordAt T e r s b).length = q :=
    size_twisted T e n _
  obtain ⟨h₁,h₂⟩ := core_reads hq hs (hw j c) (hw k d)
    (reindex_run T e hx) (reindex_run T e hy) ht
  exact row_hit T e hu hn h i (child T e j c a) (child T e k d (reflectTick K a)) h₁ h₂ hg

end ToralAbC.Nested.Descent.Shift.Paired
