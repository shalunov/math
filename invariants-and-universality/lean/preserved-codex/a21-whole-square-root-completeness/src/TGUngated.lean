import TGExtra

/-! The single first node gives compatible odd permutations on every
tree, even though its support misses every higher level. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.TraceGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
variable (T : Trees) (e : Tolerances)

theorem extra_reverses : reversing T e (fun _ => extra T) := by
  intro t
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro ht j
  obtain ⟨k,hk⟩ := quotient_onto T (ht.trans (inc T n))
    (move T _ (extra T) (π T (ht.trans (inc T n)) j))
  refine ⟨k,hk,?_⟩
  intro z
  have hv := congrArg (expose T (ht.trans (inc T n))) hk
  rw [move_view,expose_row,expose_row] at hv
  apply (expose T ht).injective
  rw [move_view,expose_row,expose_row,input_code,input_code]
  exact extra_bank T (bank T e n) hn ht (code T (n+1) j) (code T (n+1) k) hv z

theorem excess_reversal :
    ∃ g : ℕ → Branch.Vector, (∀ t, parity (g t) = 1) ∧ Compatible T g ∧
      reversing T e g ∧ ∀ n t, ¬present T n (t+1) (g (t+1)) :=
  ⟨fun _ => extra T,fun _ => extra_parity T,extra_compatible T,extra_reverses T e,
    extra_missing T⟩

end ToralAbC.Nested.TraceGauge
