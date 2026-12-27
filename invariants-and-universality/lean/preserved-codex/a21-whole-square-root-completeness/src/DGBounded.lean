import DGReading

/-! A finite-word criterion on the actual recursive family. The
single-column low-track test uses the true signed placement. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) (e : Tolerances) {n t : ℕ}

def lowAt (ht : t+1 ≤ Variable.rank T n) (j : Row T (n+1)) (z : Sites T e n) : Low n :=
  let value := (actual T e n).F.oldCode (read T e n j z) ⟨t,ht.trans (Nat.le_succ _)⟩
  fun i => value (i.castLE (room n).le)

def testAt (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1)) (N : ℕ) :=
  columnsAgree T e ht j k 1 ∧
    ∃ z : Sites T e n, ∀ i : Fin n, N ≤ i.val → lowAt T e ht k z i = lowAt T e ht j z.rev i

theorem low_reading (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1))
    {g : Branch.Vector} (hg : present T n t g) (hp : parity g = 1)
    (he : responds T ht j k g) (z : Sites T e n) (i : Fin n) :
    lowAt T e ht k z i = lowAt T e ht j z.rev i + g (label T i.val) := by
  have hh := congrArg (expose T (ht.trans (inc T n))) he
  rw [expose_row,move_view,expose_row] at hh
  have hs := signed_skew T (actual T e n) (t:=t) ht hg (code T (n+1) j) (code T (n+1) k) hh z
  rw [hp,toggle_one] at hs
  have hv := congrFun (congrFun hs (Fin.last t)) (i.castLE (room n).le)
  change _ = _ + sample T n (rho t g) (i.castLE (room n).le) at hv
  rw [rho_same hg,sample,ite_eq_left (show (i.castLE (room n).le).val < n from i.isLt)] at hv
  simp only [lowAt,read_eq]
  exact hv

theorem test_transport (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1)) (N : ℕ) :
    testAt T e ht j k N ↔
      highCompare T e ht j k (cut (bits T) (n+1)) 1 ∧ quiet T e ht j k N := by
  have eq : columnsAgree T e ht j k 1 ↔
      highCompare T e ht j k (cut (bits T) (n+1)) 1 :=
    (columns_iff T e ht j k 1).trans (actual_signed T e ht j k _ 1).symm
  rw [testAt,← eq]
  refine and_congr_right fun h => ?_
  obtain ⟨g,hg,hp,he⟩ := (columns_iff T e ht _ _ 1).mp h
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨⟨0,Nat.mul_pos (bank T e n).cells_pos (bank T e n).Lpos⟩,fun i hi => ?_⟩
    have he' := hz i hi
    rw [low_reading T e ht j k hg hp he] at he'
    rw [track_eq T e ht j k hg hp he,add_left_cancel (he'.trans (add_zero _).symm),add_zero]
  · rintro ⟨z,hz⟩
    refine ⟨⟨0,Nat.mul_pos (actual T e n).cells_pos (actual T e n).Lpos⟩,fun i hi => ?_⟩
    have he' := hz i hi
    rw [track_eq T e ht j k hg hp he] at he'
    rw [low_reading T e ht j k hg hp he,add_left_cancel (he'.trans (add_zero _).symm),add_zero]

def tightReadings :=
  ∃ (f : ℕ → ℕ) (j k : ∀ m : ℕ, Row T (f m + 1)), Tendsto f atTop atTop ∧
    ∀ t : ℕ, ∃ N : ℕ, ∀ᶠ m in atTop, ∃ ht : t+1 ≤ Variable.rank T (f m),
      testAt T e ht (j m) (k m) N

theorem reading_criterion : tightReadings T e ↔ HasBranch T := by
  rw [← tight_iff T e]
  simp only [tightReadings,tightTests,test_transport]

end ToralAbC.Nested.DualGauge
