import Base

open Set Filter
open scoped Topology

namespace LS

variable {J : Type}

/-- The nested-coset limit really is the series in the manuscript, in
enumeration order. Each output bit sees only finitely many summands. -/
theorem series_limit (e : ℕ ≃ (J × ℕ) × ℕ) (B : ℕ → Set (X J))
    (F : ℕ → X J → X J) (t : ℕ → X J)
    (hsmall : ∀ n a, a ∈ B (n+1) → ∀ b ∈ B (n+1), a (e n).1 (e n).2 = b (e n).1 (e n).2)
    (hnest : ∀ n a, a ∈ B (n+1) → a ∈ B n ∧ a + t n ∈ B n)
    (h0 : ∀ x, F 0 x = 0)
    (hstep : ∀ n x, F (n+1) x = F n x + (if x (e n).1 (e n).2 = 0 then 0 else t n))
    (g : X J → X J) (hg : ∀ n x, g x - F n x ∈ B n) :
    (∀ n, g 0 ∈ B n) ∧
    (∀ i n, i < n → t n (e i).1 (e i).2 = 0) ∧
    (∀ n x, F n x = ∑ i ∈ Finset.range n, if x (e i).1 (e i).2 = 0 then 0 else t i) ∧
    (∀ x, Tendsto (fun n => g 0 + F n x) atTop (𝓝 (g x))) := by
  have hBanti : Antitone B := antitone_nat_of_succ_le fun n a ha => (hnest n a ha).1
  have hzero (n : ℕ) : F n 0 = 0 := by
    induction n with
    | zero => exact h0 _
    | succ n ih => simp [hstep, ih]
  have hbase (n : ℕ) : g 0 ∈ B n := by simpa [hzero n] using hg n 0
  refine ⟨hbase, ?_, ?_, ?_⟩
  · intro i n hi
    have h := hsmall i _ (hBanti hi (hnest n _ (hbase _)).2) _ (hbase _)
    exact add_left_cancel (h.trans (add_zero _).symm)
  · intro n x
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [hstep, ih, Finset.sum_range_succ]
  · intro x
    refine tendsto_pi_nhds.mpr fun d => tendsto_pi_nhds.mpr fun k => ?_
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop (e.symm (d,k) + 1)] with n hn
    have h : g 0 d k = (g x - F n x) d k := by
      simpa only [Equiv.apply_symm_apply] using
        hsmall (e.symm (d,k)) _ (hbase _) _ (hBanti hn (hg n x))
    exact eq_sub_iff_add_eq.mp h

end LS
