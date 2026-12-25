module

public import IU1183WeakStar

@[expose] public section
open Set Filter Topology

namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
variable {M : Type*} [CompleteBooleanAlgebra M]

/-- Sequential continuity from below and strict positivity of increments
give approximation in mass of an arbitrary join by finite subjoins. -/
theorem finiteApproximates (p : M → ℝ) (hs : StrictMono p)
    (hc : ∀ u : ℕ → M, Monotone u → Tendsto (fun n => p (u n)) atTop (𝓝 (p (⨆ n, u n)))) :
    ∀ (s : Set M) (ε : ℝ), 0 < ε → ∃ t : Finset M, ↑t ⊆ s ∧ p (sSup s) < p (t.sup id) + ε := by
  classical
  intro s ε hε
  let R := {r : ℝ | ∃ t : Finset M, ↑t ⊆ s ∧ p (t.sup id) = r}
  have hn : R.Nonempty := ⟨_, ∅, by simp, rfl⟩
  have hb : BddAbove R := by
    refine ⟨p ⊤, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact hs.monotone le_top
  obtain ⟨q, _, hq, hmem⟩ := exists_seq_tendsto_sSup hn hb
  change ∀ n, ∃ t : Finset M, ↑t ⊆ s ∧ p (t.sup id) = q n at hmem
  choose t ht he using hmem
  let T (n : ℕ) := (Finset.range (n + 1)).biUnion t
  have hT (n : ℕ) : ↑(T n) ⊆ s := by
    intro x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (show x ∈ T n from hx)
    exact ht j hxj
  let u (n : ℕ) := (T n).sup id
  have hu : Monotone u := by
    intro i j hij
    exact Finset.sup_mono (Finset.biUnion_subset_biUnion_of_subset_left t
      (Finset.range_mono (Nat.succ_le_succ hij)))
  have lower : sSup R ≤ p (⨆ n, u n) := by
    apply le_of_tendsto hq
    refine Eventually.of_forall fun n => ?_
    rw [← he n]
    have hsub : t n ⊆ T n :=
      Finset.subset_biUnion_of_mem t (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact hs.monotone ((Finset.sup_mono hsub).trans (le_iSup u n))
  have cover : sSup s ≤ ⨆ n, u n := by
    refine sSup_le fun x hx => ?_
    have hle : p (x ⊔ ⨆ n, u n) ≤ sSup R := by
      rw [sup_iSup]
      apply le_of_tendsto (hc (fun n => x ⊔ u n) (fun _ _ h => sup_le_sup le_rfl (hu h)))
      refine Eventually.of_forall fun n => le_csSup hb ⟨insert x (T n), ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact insert_subset hx (hT n)
      · rw [Finset.sup_insert]
        rfl
    by_contra h
    have hlt : (⨆ n, u n) < x ⊔ ⨆ n, u n :=
      lt_of_le_not_ge le_sup_right (fun e => h (le_sup_left.trans e))
    exact (hs hlt).not_ge (hle.trans lower)
  have hlt : p (sSup s) - ε < p (⨆ n, u n) :=
    (sub_lt_self _ hε).trans_le (hs.monotone cover)
  obtain ⟨n, hn⟩ := ((hc u hu).eventually (lt_mem_nhds hlt)).exists
  exact ⟨T n, hT n, sub_lt_iff_lt_add.mp hn⟩

#print axioms finiteApproximates
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
