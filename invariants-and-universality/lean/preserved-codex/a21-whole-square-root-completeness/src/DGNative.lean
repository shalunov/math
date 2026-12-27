import DGTerminal

/-! The original scheduled phase, its actual finite permutation and high-key test,
on arbitrary input tree histories. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) (e : Tolerances) {n t : ℕ}

theorem rank_cap (n : ℕ) : Variable.rank T n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := rank_step T n
    omega

theorem modes_available (n : ℕ) : 3 ≤ (bank T e n).F.groups.val := by
  refine le_trans ?_ (groups_large T n)
  have := R_large (n+1)
  nlinarith

def recoded (n : ℕ) (j : Row T (n+1)) (w : Word Bits (n+1)) (z : Slot T e n) :=
  let B := bank T e n
  rowLabel (k:=B.k) (s:=(H T e n).val) (d:=B.F.grid.ratio.val)
    ((words T B (stage T e n).past).instruction.perm w
      ((finCongr B.columns).symm z,B.F.newCode.symm (code T (n+1) j)))

theorem recoded_eq (n : ℕ) (j : Row T (n+1)) (w : Word Bits (n+1)) (z : Slot T e n) :
    recoded T e n j w z = stream T (bank T e n) (code T (n+1) j) z := by
  let B := bank T e n
  let x : B.Out := code T (n+1) j
  refine (native_read T B (stage T e n).past w (B.F.newCode.symm x) z).trans ?_
  exact congrArg (fun j₀ => stream T B j₀ z) (B.F.newCode.apply_symm_apply x)

def highCompare (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1))
    (w : Word Bits (n+1)) (b : ZMod 2) :=
  ∀ z : Slot T e n, ∀ i : Fin (t+1),
    (bank T e n).topAt (i.castLE (ht.trans (Nat.le_succ _))) (recoded T e n j w z) =
    (bank T e n).topAt (i.castLE (ht.trans (Nat.le_succ _))) (recoded T e n k w (toggle b z))

theorem actual_signed (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1))
    (w : Word Bits (n+1)) (b : ZMod 2) :
    highCompare T e ht j k w b ↔
      ∃ g, present T n t g ∧ parity g = b ∧
        π T (ht.trans (inc T n)) k = move T (ht.trans (inc T n)) g (π T (ht.trans (inc T n)) j) := by
  have hh := rank_cap T n
  have hv := signed_iff T (bank T e n) (t:=t) ht (by omega) (modes_available T e n)
    (code T (n+1) j) (code T (n+1) k) b
  simp only [highCompare,recoded_eq,← (expose T (ht.trans (inc T n))).injective.eq_iff,
    move_view,expose_row]
  exact hv

theorem actual_blocked (hn : 0 < n) (ht : 2 ≤ Variable.rank T n)
    (j k : Row T (n+1)) (w : Word Bits (n+1))
    (he : π T (ht.trans (inc T n)) k =
      move T (ht.trans (inc T n)) (extra T) (π T (ht.trans (inc T n)) j)) :
    ¬ highCompare T e (t:=1) ht j k w 1 := by
  intro ha
  simp only [highCompare,recoded_eq] at ha
  have hh := congrArg (expose T (ht.trans (inc T n))) he
  rw [expose_row,move_view,expose_row] at hh
  obtain ⟨c,hc⟩ := switch_surj (bank T e n) (modes_available T e n) true
  have hk := cell_key T (bank T e n) (t:=1) ht (code T (n+1) j) (code T (n+1) k) 1 ha c (Fin.last 1)
  dsimp only at hk
  erw [use_prefix T (bank T e n) ht,use_prefix T (bank T e n) ht,hc,hh] at hk
  exact extra_blocked T hn _ hk

theorem corrected_probe (n : ℕ) (w : Word Bits (n+1)) (i : Fin (n+1)) :
    1023/1024 ≤ fbar (List.ofFn (recoded T e n (origin T n) w))
      (List.ofFn (recoded T e n (probe T n i) w)) := by
  have hh (j : Row T (n+1)) :
      recoded T e n j w = stream T (bank T e n) (code T (n+1) j) :=
    funext (recoded_eq T e n j w)
  rw [hh,hh]
  simp only [origin,probe,apply_symm_apply]
  refine le_trans (b:=1-4/(radix n:ℝ)) ?_ (test_chart T (bank T e n) i)
  have hr : (4096:ℝ) ≤ radix n := by exact_mod_cast big n
  rw [le_sub_comm,div_le_iff₀ (by linarith)]
  linarith

end ToralAbC.Nested.DualGauge
