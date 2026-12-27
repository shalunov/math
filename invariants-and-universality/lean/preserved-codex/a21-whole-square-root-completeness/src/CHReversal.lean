import CHLevels

/-! Branch detection at the level of the actual finite quotient permutations. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
variable (T : Trees) (e : Tolerances) {n t : ℕ}

theorem inherited (ht : t+1 ≤ Variable.rank T n) {g : Branch.Vector} (hg : present T n t g)
    (j k : Row T (n+1))
    (he : π T (ht.trans (inc T n)) k = move T (ht.trans (inc T n)) g
      (π T (ht.trans (inc T n)) j)) (z : Slot T e n) :
    π T ht (input T e n k z) = move T ht g (π T ht (input T e n j (toggle (parity g) z))) := by
  have hv := congrArg (expose T (ht.trans (inc T n))) he
  rw [move_view,expose_row,expose_row] at hv
  apply (expose T ht).injective
  rw [move_view,expose_row,expose_row,input_code,input_code]
  exact (bank T e n).skew ht hg (code T (n+1) j) (code T (n+1) k) hv z

theorem collapsed {d : ℕ} (hd : d ≤ t) (ht : t+1 ≤ Variable.rank T n)
    {g : Branch.Vector} (hg : present T n t g) (heven : parity g = 0)
    (j k : Row T (n+1))
    (he : π T (ht.trans (inc T n)) k = move T (ht.trans (inc T n)) g
      (π T (ht.trans (inc T n)) j)) (z : Slot T e n) :
    π T ((Nat.succ_le_succ hd).trans ht) (input T e n k z) =
      π T ((Nat.succ_le_succ hd).trans ht) (input T e n j z) ↔ rho d g = 0 := by
  have h := inherited T e ht hg j k he z
  rw [heven,toggle_zero] at h
  rw [← collapse_iff T hd ht hg (π T ht (input T e n j z)),← h,lower_row,lower_row]

def reversing (g : ℕ → Branch.Vector) :=
  ∀ t, ∀ᶠ n in atTop, ∀ (ht : t+1 ≤ Variable.rank T n) (j : Row T (n+1)),
    ∃ k : Row T (n+1), π T (ht.trans (inc T n)) k =
      move T (ht.trans (inc T n)) (g t) (π T (ht.trans (inc T n)) j) ∧
    ∀ z : Slot T e n,
      π T ht (input T e n k z) = move T ht (g t) (π T ht (input T e n j z.rev))

theorem reversal_iff :
    (∃ g : ℕ → Branch.Vector, (∀ t, parity (g t) = 1) ∧
    (∀ t, ∀ᶠ n in atTop, present T n t (g t)) ∧ Compatible T g ∧ reversing T e g) ↔
    HasBranch T := by
  rw [← odd_actions_iff T e]
  constructor
  · rintro ⟨g,hg,hp,hc,_⟩
    refine ⟨g,hg,hp,hc,?_⟩
    intro t
    filter_upwards [hp t] with n hn
    intro ht j
    obtain ⟨k,hk,ho⟩ := skew_closed T e ht hn j
    exact ⟨k,hk,fun z => by simpa only [hg t,toggle_one] using ho z⟩
  · rintro ⟨g,hg,hp,hc,_⟩
    refine ⟨g,hg,hp,hc,?_⟩
    intro t
    filter_upwards [hp t] with n hn
    intro ht j
    obtain ⟨k,hk⟩ := quotient_onto T (ht.trans (inc T n))
      (move T (ht.trans (inc T n)) (g t) (π T (ht.trans (inc T n)) j))
    exact ⟨k,hk,fun z => by simpa only [hg t,toggle_one] using inherited T e ht hn j k hk z⟩

end ToralAbC.Nested.Channel
