import VLevels

/-! Free, subordinate actions on the actual finite quotient, with the inherited
subgroup acting on the aligned old quotient word by the parity skew. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

variable (T : Trees) (e : Tolerances) {n t u : ℕ}

def move (h : t ≤ rank T n) (g : Branch.Vector) : Perm (Q T h) :=
  ((expose T h).trans (act T n t g)).trans (expose T h).symm

theorem move_view (h : t ≤ rank T n) (g : Branch.Vector) (q : Q T h) :
    expose T h (move T h g q) = act T n t g (expose T h q) := by
  rw [move,trans_apply,apply_symm_apply,trans_apply]

theorem move_zero (h : t ≤ rank T n) (q : Q T h) : move T h 0 q = q := by
  apply (expose T h).injective
  rw [move_view,act_zero]

theorem move_add (h : t ≤ rank T n) (g f : Branch.Vector) (q : Q T h) :
    move T h (g+f) q = move T h g (move T h f q) := by
  apply (expose T h).injective
  rw [move_view,move_view,move_view,act_add]

theorem free (h : t+1 ≤ rank T n) {g : Branch.Vector} (hg : present T n t g) (q : Q T h)
    (he : move T h g q = q) : g = 0 :=
  act_free hg (expose T h q) ((move_view T h g q).symm.trans (congrArg (expose T h) he))

theorem predecessor (h : t+1 ≤ u) (k : u ≤ rank T n) (g : Branch.Vector) (q : Q T k) :
    lower T h k (move T k g q) = move T (h.trans k) (rho t g) (lower T h k q) := by
  apply (expose T _).injective
  rw [lower_view,move_view,move_view,lower_view,subordinate]

theorem quotient_onto (h : t ≤ rank T n) : Surjective (π T h) :=
  fun q => Quotient.exists_rep q

theorem skew_old (ht : t+1 ≤ rank T n) {g : Branch.Vector} (hg : present T n t g)
    (j k : Row T (n+1))
    (he : π T (ht.trans (inc T n)) k = move T (ht.trans (inc T n)) g
      (π T (ht.trans (inc T n)) j)) (z : Column T e n) :
    π T ht (old T e n k z) = move T ht g (π T ht (old T e n j (toggle (parity g) z))) := by
  have hv := congrArg (expose T (ht.trans (inc T n))) he
  rw [move_view,expose_row,expose_row] at hv
  apply (expose T ht).injective
  rw [move_view,expose_row,expose_row,old,old,old_code,old_code]
  refine (frame T e n).skew T ht hg (toNext T e n j) (toNext T e n k) ?_ z
  erw [new_code T e n k,new_code T e n j]
  exact hv

theorem skew_closed (ht : t+1 ≤ rank T n) {g : Branch.Vector} (hg : present T n t g)
    (j : Row T (n+1)) :
    ∃ k : Row T (n+1), π T (ht.trans (inc T n)) k = move T (ht.trans (inc T n)) g
      (π T (ht.trans (inc T n)) j) ∧ ∀ z : Column T e n,
    π T ht (old T e n k z) = move T ht g (π T ht (old T e n j (toggle (parity g) z))) := by
  obtain ⟨k,hk⟩ := quotient_onto T (ht.trans (inc T n))
    (move T (ht.trans (inc T n)) g (π T (ht.trans (inc T n)) j))
  exact ⟨k,hk,skew_old T e ht hg j k hk⟩

theorem distinct_orbit (ht : t+1 ≤ rank T n) {g : Branch.Vector} (hg : present T n t g)
    (hne : g ≠ 0) (j : Row T (n+1)) :
    ∃ k : Row T (n+1), π T (ht.trans (inc T n)) k ≠ π T (ht.trans (inc T n)) j ∧
      ∀ z : Column T e n, π T ht (old T e n k z) =
        move T ht g (π T ht (old T e n j (toggle (parity g) z))) := by
  obtain ⟨k,hk,hz⟩ := skew_closed T e ht hg j
  exact ⟨k,fun he => hne (free T _ (include_old hg) _ (hk.symm.trans he)),hz⟩

end ToralAbC.Nested.Variable
