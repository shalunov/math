import IU1853FullInduction

open Set Function MeasureTheory
open scoped Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

open Milliken Milliken.HL

/-- The actual matrix on the selected tree, retaining the common
frontier of all roots, with representatives at allowed heights. -/
theorem rooted_mono_on_selected {ι : Type} [Nonempty ι] [Finite ι]
    (c : (ι → BinNode) → Bool) {s : ℕ → ℕ} (hs : StrictMono s) (h0 : s 0 = 0) :
    ∃ j, ∃ r ∈ vectorLevel s j, ∃ b : Bool, ∃ M : ι → Set BinNode,
      OnTree s M ∧ CoversAbove s (j+1) r M ∧ ∀ z, InProduct M z → c z = b := by
  let Q := {z | c z = false}
  by_cases h : SomewhereBox s Qᶜ
  · obtain ⟨d,r,hr,M,ht,hc,hQ⟩ := h
    cases d with
    | zero =>
      obtain ⟨i⟩ := ‹Nonempty ι›
      obtain ⟨_,hj,_⟩ := hr i
      exact (Nat.not_lt_zero _ hj).elim
    | succ j =>
      let t (i : ι) := padLevel (s j) (r i)
      have he : t ∈ vectorLevel s j := by
        intro i
        obtain ⟨k,hk,hk'⟩ := hr i
        exact padLevel_length (hk'.trans_le (hs.monotone (Nat.le_of_lt_succ hk)))
      exact ⟨j,t,he,true,M,ht,fun i u hu hp =>
        hc i u hu ((padLevel_prefix _ _).trans hp),
        fun z hz => Bool.eq_true_of_not_eq_false (hQ z hz)⟩
  · obtain ⟨M,ht,hc,hQ⟩ := oneHD_all ι s hs h0 Q h
    exact ⟨0,fun _ => [],fun _ => h0.symm,false,M,ht,fun i u hu _ => hc i u hu,hQ⟩

/-- The sampled theorem contradicts the exact positive-depth obstruction
of the original analytic pair. The Fréchet ideal stays fixed. -/
theorem printed_1853_analytic_pair_separated {N : Type*} [Countable N]
    (I : PrintedIdeal N) (hF : IsFrechet I) (ha : AnalyticSet (analyticIdealCodes I))
    (hb : AnalyticSet (analyticIdealCodes (polar I))) : IsCountablySeparated I := by
  by_contra hn
  obtain ⟨n,_,f,s,h0,hs,hmiss⟩ := printed_1853_positive_frontier_obstruction I hF ha hb hn
  let _ : Nonempty (Front n) := ⟨frontBase n⟩
  obtain ⟨j,r,hr,b,M,_,hc,hcol⟩ := rooted_mono_on_selected f hs h0
  exact hmiss j r (fun i => (hr i).le) b ⟨M,hc,hcol⟩

/-- The implication (1) to (2) of Classification of orthogonal pairs. -/
theorem printed_1853_analytic_pair_countable {N : Type*} [Countable N] [Infinite N]
    (I : PrintedIdeal N) (hF : IsFrechet I) (ha : AnalyticSet (analyticIdealCodes I))
    (hb : AnalyticSet (analyticIdealCodes (polar I))) :
    omegaWitnessNumber I ≤ ℵ₀ ∧ omegaWitnessNumber (polar I) ≤ ℵ₀ :=
  analytic_separated_pair_countable I hF ha hb (printed_1853_analytic_pair_separated I hF ha hb)

#print axioms rooted_mono_on_selected
#print axioms printed_1853_analytic_pair_separated
#print axioms printed_1853_analytic_pair_countable

end InvariantsUniversality.Return.CountableSeparation
