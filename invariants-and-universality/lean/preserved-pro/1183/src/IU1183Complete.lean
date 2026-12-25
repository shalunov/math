module
public import IU1183WeakStar
@[expose] public section
open Function Filter Topology
open scoped symmDiff
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open ProbabilityAlgebra

/-- Metric completeness follows from finite approximation of arbitrary joins.
The lattice liminf of a rapidly Cauchy sequence agrees with each term away
from the join of all subsequent changes. -/
theorem abstractComplete (M : Type*) [CompleteBooleanAlgebra M] [MetricSpace M]
    [ProbabilityAlgebra M] : CompleteSpace M := by
  classical
  have countableBound (f : ℕ → M) (g : ℕ → ℝ) (hg : Summable g)
      (hfg : ∀ k, mass (f k) ≤ g k) : mass (⨆ k, f k) ≤ ∑' k, g k := by
    have hfin (t : Finset ℕ) : mass (t.sup f) ≤ ∑ k ∈ t, g k := by
      induction t using Finset.induction_on with
      | empty => rw [Finset.sup_empty, mass_bot, Finset.sum_empty]
      | @insert i t hi ih =>
        rw [Finset.sup_insert, Finset.sum_insert hi]
        exact (le_add_of_nonneg_right (mass_nn (f i ⊓ t.sup f))).trans
          ((modular _ _).le.trans (add_le_add (hfg i) ih))
    change mass (sSup (Set.range f)) ≤ _
    by_contra! h
    obtain ⟨s,hs,hε⟩ := approx (Set.range f) _ (sub_pos.mpr h)
    let t := s.image (invFun f)
    have hle : s.sup id ≤ t.sup f := by
      apply Finset.sup_le
      intro x hx
      exact Finset.le_sup_of_le (Finset.mem_image_of_mem (invFun f) hx)
        (invFun_eq (hs hx)).ge
    have ht : mass (s.sup id) ≤ ∑' k, g k :=
      (mass_mono hle).trans ((hfin t).trans (hg.sum_le_tsum t
        (fun i _ => (mass_nn _).trans (hfg i))))
    exact hε.not_ge (by linarith)
  let b (k : ℕ) := (1/2 : ℝ) ^ k
  have hb : Summable b := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Metric.complete_of_convergent_controlled_sequences b (fun _ => by unfold b; positivity) ?_
  intro u hu
  let L := ⨆ j : ℕ, ⨅ k : ℕ, u (k + j)
  let d (k : ℕ) := u k ∆ u (k+1)
  have hd (k : ℕ) : mass (d k) ≤ b k := by
    have h := hu k k (k+1) le_rfl (Nat.le_succ _)
    rw [dist_eq] at h
    exact h.le
  refine ⟨L, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_sum_nat_add b)
    (fun _ => dist_nonneg) (fun n => ?_)
  let B := ⨆ k : ℕ, d (k+n)
  have htail (k : ℕ) : u n ∆ u (k+n) ≤ B := by
    induction k with
    | zero => rw [zero_add,symmDiff_self]; exact bot_le
    | succ k ih =>
      rw [Nat.succ_add]
      exact (symmDiff_triangle _ (u (k+n)) _).trans
        (sup_le ih (le_iSup (fun j : ℕ => d (j+n)) k))
  have hlim : u n ∆ L ≤ B := by
    apply symmDiff_le
    · rw [sup_comm, ← sdiff_le_iff]
      refine le_iSup_of_le n (le_iInf fun k => ?_)
      rw [sdiff_le_iff, sup_comm]
      exact (symmDiff_le_iff.mp (htail k)).1
    · apply iSup_le
      intro j
      refine iInf_le_of_le n ?_
      rw [Nat.add_comm n j]
      exact (symmDiff_le_iff.mp (htail j)).2
  rw [dist_eq]
  exact (mass_mono hlim).trans (countableBound (fun k => d (k+n)) (fun k => b (k+n))
    ((summable_nat_add_iff n).mpr hb) (fun k => hd (k+n)))

#print axioms abstractComplete
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
