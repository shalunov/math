import DGLinks

/-! The compactness condition cannot be discarded. Every tree permits
simultaneous exact high-track reversals at every finite stage. For
well-founded inputs these comparisons escape every fixed cutoff on
at least one level, even along any proposed cofinal subsequence. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) (e : Tolerances)

theorem finite_reversals (n : ℕ) (j : Row T (n+1)) :
    ∃ k : Row T (n+1), ∀ t : ℕ, ∀ h : t+1 ≤ Variable.rank T n,
      columnsAgree T e h j k 1 := by
  by_cases hz : Variable.rank T n = 0
  · exact ⟨j,fun t h => False.elim (by omega)⟩
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hz
  obtain ⟨u,hu⟩ := (active_level T n r).mpr hr.ge
  let g : Branch.Vector := Finsupp.single u 1
  have hg : present T n r g := by
    intro v hv
    have hv' : v = u := by simpa [g] using hv
    exact hv'.symm ▸ hu
  have hp : parity g = 1 := by simp [parity,g]
  let hh : r+1 ≤ Variable.rank T (n+1) := hr.ge.trans (inc T n)
  obtain ⟨k,hk⟩ := quotient_onto T hh (move T hh g (π T hh j))
  refine ⟨k,?_⟩
  intro t h
  have ht : t ≤ r := by omega
  apply (columns_iff T e h j k 1).mpr
  refine ⟨rho t g,project_group ht hg,(rho_parity _ _).trans hp,?_⟩
  have he := congrArg (lower T (Nat.succ_le_succ ht) hh) hk
  rw [predecessor,lower_row,lower_row] at he
  exact he

theorem drifting (hw : ¬HasBranch T) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop)
    (j k : ∀ m : ℕ, Row T (f m + 1))
    (h : ∀ m t, ∀ ht : t+1 ≤ Variable.rank T (f m), columnsAgree T e ht (j m) (k m) 1) :
    ∃ t : ℕ, ∀ N : ℕ, ∃ᶠ m in atTop, ∃ ht : t+1 ≤ Variable.rank T (f m),
      ∀ z : Sites T e (f m), ∃ i : Fin (f m), N ≤ i.val ∧
        lowAt T e ht (k m) z i ≠ lowAt T e ht (j m) z.rev i := by
  by_contra! hn
  apply hw
  apply (reading_criterion T e).mp
  refine ⟨f,j,k,hf,?_⟩
  intro t
  obtain ⟨N,hN⟩ := hn t
  refine ⟨N,?_⟩
  filter_upwards [hN,hf.eventually (eventual_rank T (t+1))] with m hm ht
  exact ⟨ht,h m t ht,hm ht⟩

end ToralAbC.Nested.DualGauge
