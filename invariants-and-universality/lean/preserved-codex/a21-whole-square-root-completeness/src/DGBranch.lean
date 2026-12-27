import DGCompact

/-! The finite observable criterion is equivalent to an actual branch.
All the levels for a given n use the same two true row numbers. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) (e : Tolerances)

def shiftedOrigin (g : ℕ → Branch.Vector) (n : ℕ) : Row T (n+1) :=
  (code T (n+1)).symm (fun i => sample T (n+1) (g i.val))

theorem shift_responds (g : ℕ → Branch.Vector)
    (hc : ∀ d t, d ≤ t → rho d (g t) = g d) {n t : ℕ} (ht : t+1 ≤ Variable.rank T n) :
    responds T ht (origin T n) (shiftedOrigin T g n) (g t) := by
  apply (expose T (ht.trans (inc T n))).injective
  rw [move_view,expose_row,expose_row,shiftedOrigin,origin,apply_symm_apply,apply_symm_apply]
  funext i
  change sample T (n+1) (g i.val) =
    0 + sample T (n+1) (rho i.val (g t))
  rw [hc i.val t (Nat.le_of_lt_succ i.isLt),zero_add]

theorem test_from_branch (h : HasBranch T) : tightTests T e := by
  obtain ⟨g,hl,hc,hp⟩ := (odd_iff T).mpr h
  refine ⟨id,origin T,shiftedOrigin T g,tendsto_id,?_⟩
  intro t
  have hv := (eventual_level T t (g t)).mp (hl t)
  obtain ⟨N,hN⟩ := hv.exists
  refine ⟨N,?_⟩
  filter_upwards [eventual_rank T (t+1),hv] with n ht hg
  have he := shift_responds T g hc ht
  exact ⟨ht,(actual_signed T e ht _ _ _ 1).mpr ⟨g t,hg,hp t,he⟩,
    (quiet_iff T e ht _ _ hg (hp t) he N).mpr hN⟩

theorem tight_iff : tightTests T e ↔ HasBranch T :=
  ⟨extract_tests T e,test_from_branch T e⟩

end ToralAbC.Nested.DualGauge
