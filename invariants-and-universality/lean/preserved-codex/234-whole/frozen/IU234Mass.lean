import IU234Base

/-! Corollary 2.3.4, weighted intervals and the cost of all encoded disagreements. -/

open Filter Topology
noncomputable section
namespace IU234

/-- Wait until all remaining weights are small, then stop at the first crossing. -/
theorem crossing (w : Weights) (k N : ℕ) :
    ∃ b e : ℕ, N ≤ b ∧ b < e ∧ (∀ i, b ≤ i → w.w i ≤ eps k) ∧
      w.w k ≤ ∑ i ∈ Finset.Ico b e, w.w i ∧
      (∑ i ∈ Finset.Ico b e, w.w i) ≤ w.w k + eps k := by
  classical
  obtain ⟨M, hM⟩ := eventually_atTop.1 (w.small.eventually (gt_mem_nhds (eps_pos k)))
  let b := max N M
  have hsmall : ∀ i, b ≤ i → w.w i ≤ eps k :=
    fun i hi => (hM i ((le_max_right N M).trans hi)).le
  have hit : ∃ e, b ≤ e ∧ w.w k ≤ ∑ i ∈ Finset.Ico b e, w.w i := by
    obtain ⟨e, hbe, he⟩ := exists_lt_of_tendsto_atTop w.large b
      ((∑ i ∈ Finset.range b, w.w i) + w.w k)
    refine ⟨e, hbe, ?_⟩
    change (∑ i ∈ Finset.range b, w.w i) + w.w k < ∑ i ∈ Finset.range e, w.w i at he
    rw [← Finset.sum_range_add_sum_Ico w.w hbe] at he
    exact (lt_of_add_lt_add_left he).le
  obtain ⟨hbe, he⟩ := Nat.find_spec hit
  have hlt : b < Nat.find hit := by
    refine lt_of_le_of_ne hbe fun h => ?_
    rw [← h, Finset.Ico_self, Finset.sum_empty] at he
    exact (w.pos k).not_ge he
  refine ⟨b, Nat.find hit, le_max_left _ _, hlt, hsmall, he, ?_⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le b |>.trans_lt hlt))
  have hbj : b ≤ j := by omega
  have hprev : (∑ i ∈ Finset.Ico b j, w.w i) < w.w k :=
    lt_of_not_ge fun h => Nat.find_min hit (m := j) (by omega) ⟨hbj, h⟩
  rw [hj, Finset.sum_Ico_succ_top hbj]
  exact add_le_add hprev.le (hsmall j hbj)

private theorem cost_nonneg_all (w : Weights) (x y : Tape) (i : ℕ) :
    0 ≤ cost w x y i := by
  unfold cost
  split
  · exact le_rfl
  · exact (w.pos i).le

/-- The filler contributes zero. On an interval the two costs differ by at most
the prescribed error, including when there is no disagreement. -/
private theorem interval_cost (w : Weights) (x y x' y' : Tape) (k a b e : ℕ)
    (hab : a ≤ b) (hbe : b ≤ e)
    (hw : w.w k ≤ ∑ i ∈ Finset.Ico b e, w.w i ∧
      (∑ i ∈ Finset.Ico b e, w.w i) ≤ w.w k + eps k)
    (hc : ∀ i, a ≤ i → i < e → (x' i ≠ y' i ↔ b ≤ i ∧ x k ≠ y k)) :
    cost w x y k ≤ ∑ i ∈ Finset.Ico a e, cost w x' y' i ∧
    (∑ i ∈ Finset.Ico a e, cost w x' y' i) ≤ cost w x y k + eps k := by
  have hf : (∑ i ∈ Finset.Ico a b, cost w x' y' i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hai, hib⟩ := Finset.mem_Ico.mp hi
    have heq : x' i = y' i := by
      by_contra h
      exact hib.not_ge ((hc i hai (hib.trans_le hbe)).mp h).1
    simp [cost, heq]
  rw [← Finset.sum_Ico_consecutive _ hab hbe, hf, zero_add]
  by_cases h : x k = y k
  · have hz : (∑ i ∈ Finset.Ico b e, cost w x' y' i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨hbi, hie⟩ := Finset.mem_Ico.mp hi
      have heq : x' i = y' i := by
        by_contra hne
        exact ((hc i (hab.trans hbi) hie).mp hne).2 h
      simp [cost, heq]
    rw [hz]
    simp [cost, h, (eps_pos k).le]
  · have hfull : (∑ i ∈ Finset.Ico b e, cost w x' y' i) =
        ∑ i ∈ Finset.Ico b e, w.w i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hbi, hie⟩ := Finset.mem_Ico.mp hi
      exact ite_eq_right ((hc i (hab.trans hbi) hie).mpr ⟨hbi, h⟩)
    rw [hfull, cost, ite_eq_right h]
    exact hw

/-- Comparison on cofinal block endpoints, with a summable total overhead. -/
theorem exact_encoding (w : Weights) (h : Tape → Tape) (m b : ℕ → ℕ)
    (hm : m 0 = 0) (hs : ∀ k, m k ≤ b k ∧ b k < m (k+1))
    (hw : ∀ k, w.w k ≤ ∑ i ∈ Finset.Ico (b k) (m (k+1)), w.w i ∧
      (∑ i ∈ Finset.Ico (b k) (m (k+1)), w.w i) ≤ w.w k + eps k)
    (hc : ∀ k i, m k ≤ i → i < m (k+1) → ∀ x y,
      (h x i ≠ h y i ↔ b k ≤ i ∧ x k ≠ y k)) :
    ∀ x y, Ew w x y ↔ Ew w (h x) (h y) := by
  intro x y
  have hmono : StrictMono m := strictMono_nat_of_lt_succ fun k =>
    (hs k).1.trans_lt (hs k).2
  have cmp (n : ℕ) :
      (∑ i ∈ Finset.range n, cost w x y i) ≤
        ∑ i ∈ Finset.range (m n), cost w (h x) (h y) i ∧
      (∑ i ∈ Finset.range (m n), cost w (h x) (h y) i) ≤
        ∑ i ∈ Finset.range n, (cost w x y i + eps i) := by
    induction n with
    | zero => simp [hm]
    | succ k ih =>
      have step := interval_cost w x y (h x) (h y) k (m k) (b k) (m (k+1))
        (hs k).1 (hs k).2.le (hw k) (fun i hi hi' => hc k i hi hi' x y)
      rw [← Finset.sum_range_add_sum_Ico _ (hmono (Nat.lt_succ_self k)).le,
        Finset.sum_range_succ, Finset.sum_range_succ]
      exact ⟨add_le_add ih.1 step.1, add_le_add ih.2 step.2⟩
  unfold Ew
  constructor
  · intro hxy
    refine summable_of_sum_range_le (c := ∑' i, (cost w x y i + eps i))
      (cost_nonneg_all w (h x) (h y)) fun n => ?_
    have hsub : Finset.range n ⊆ Finset.range (m n) :=
      Finset.range_mono (hmono.id_le n)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => cost_nonneg_all w (h x) (h y) i)).trans ((cmp n).2.trans ?_)
    exact (hxy.add eps_sum).sum_le_tsum _ fun i _ =>
      add_nonneg (cost_nonneg_all w x y i) (eps_pos i).le
  · intro hxy
    refine summable_of_sum_range_le (c := ∑' i, cost w (h x) (h y) i)
      (cost_nonneg_all w x y) fun n => (cmp n).1.trans ?_
    exact hxy.sum_le_tsum _ fun i _ => cost_nonneg_all w (h x) (h y) i

end IU234
