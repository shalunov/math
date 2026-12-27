import DGRealization

/-! Literal readings of the new recursive book at its own geometry. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) (e : Tolerances) {n t : ℕ}

abbrev Sites (n : ℕ) := (actual T e n).Col
abbrev entryAt (n : ℕ) := (alternate T).entry e n

def atSite (n : ℕ) : Sites T e n ≃ ColOf (entryAt T e n) :=
  (finCongr (actual T e n).columns).symm.trans (colMap (actual_entry T e n))

def atRow (n : ℕ) : Row T (n+1) ≃ RowOf (entryAt T e n) :=
  ((code T (n+1)).trans (actual T e n).F.newCode.symm).trans (rowMap (actual_entry T e n)).symm

def read (n : ℕ) (j : Row T (n+1)) (z : Sites T e n) :=
  let P := entryAt T e n
  rowLabel (s:=(phaseAt T e n).s.val) (d:=P.ratio.val)
    (P.instruction.perm (cut (bits T) (n+1)) (atSite T e n z,atRow T e n j))

theorem read_eq (n : ℕ) (j : Row T (n+1)) (z : Sites T e n) :
    read T e n j z = stream T (actual T e n) (code T (n+1) j) z := by
  refine ((entryAt T e n).reads (cut (bits T) (n+1)) _).trans ?_
  unfold atSite atRow
  erw [carry_letter (actual_entry T e n),trans_apply,apply_symm_apply]
  let B := actual T e n
  let x : B.Out := code T (n+1) j
  let y : B.Col := z
  change physical T B (B.F.newCode (B.F.newCode.symm x)) ((finCongr B.columns).symm y) =
    stream T B x y
  rw [apply_symm_apply,physical,apply_symm_apply]

theorem reading_unique (n : ℕ) : Readable (read T e n) := by
  intro j k u m hu hend hm he
  apply sync T (actual T e n) (code T (n+1) j) (code T (n+1) k) u m hu hend hm
  intro i hi hx hy
  simpa only [read_eq] using he i hi hx hy

theorem reading_probe (n : ℕ) (i : Fin (n+1)) :
    1023/1024 ≤ fbar (List.ofFn (read T e n (origin T n)))
      (List.ofFn (read T e n (probe T n i))) := by
  have hh (j : Row T (n+1)) :
      read T e n j = stream T (actual T e n) (code T (n+1) j) :=
    funext (read_eq T e n j)
  rw [hh,hh]
  simp only [origin,probe,apply_symm_apply]
  refine le_trans (b:=1-4/(radix n:ℝ)) ?_ (test_chart T (actual T e n) i)
  have hr : (4096:ℝ) ≤ radix n := by exact_mod_cast big n
  rw [le_sub_comm,div_le_iff₀ (by linarith)]
  linarith

def columnsAgree (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1)) (b : ZMod 2) :=
  ∀ z : Sites T e n, ∀ i : Fin (t+1),
    (actual T e n).topAt (i.castLE (ht.trans (Nat.le_succ _))) (read T e n j z) =
    (actual T e n).topAt (i.castLE (ht.trans (Nat.le_succ _))) (read T e n k (toggle b z))

theorem columns_iff (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1)) (b : ZMod 2) :
    columnsAgree T e ht j k b ↔
      ∃ g, present T n t g ∧ parity g = b ∧ responds T ht j k g := by
  have hh := rank_le T n
  have hw : 3 ≤ (config T n).groups.val := by
    refine le_trans ?_ (groups_large T n)
    have := R_large (n+1)
    nlinarith
  have hv := signed_iff T (actual T e n) (t:=t) ht (by omega) hw
    (code T (n+1) j) (code T (n+1) k) b
  simp only [columnsAgree,read_eq,responds,← (expose T (ht.trans (inc T n))).injective.eq_iff,
    move_view,expose_row]
  exact hv

end ToralAbC.Nested.DualGauge
