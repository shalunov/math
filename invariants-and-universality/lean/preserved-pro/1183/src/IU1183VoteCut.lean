module
public import IU1183MassPath
@[expose] public section
open MeasureTheory Set
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open EventMeasureAlgebra
set_option maxHeartbeats 700000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The symmetric-difference metric on any chain is the distance between masses. -/
theorem event_dist_chain {s : Set (EventMeasureAlgebra μ)} (hs : IsChain (· ≤ ·) s)
    {a b : EventMeasureAlgebra μ} (ha : a ∈ s) (hb : b ∈ s) :
    dist a b = dist (eventMass a) (eventMass b) := by
  have d {u v : EventMeasureAlgebra μ} (h : u ≤ v) :
      dist v u = dist (eventMass v) (eventMass u) := by
    have hm := eventMass_modular u (v \ u)
    have hu : Disjoint u (v \ u) := (le_sdiff.mp (le_refl (v \ u))).2.symm
    rw [sup_sdiff_cancel_right h,hu.eq_bot,eventMass_bot] at hm
    change eventMass ((v \ u) ⊔ (u \ v)) = _
    rw [sdiff_eq_bot_iff.mpr h,sup_bot_eq,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr ((eventMass_strictMono μ).monotone h))]
    linarith
  rcases hs.total ha hb with h | h
  · rw [dist_comm,dist_comm (eventMass a)]
    exact d h
  · exact d h

/-- A cut that varies continuously modulo null sets and has literal empty
and full representatives on the two constant parts of its parameter range. -/
theorem vote_cut (μ : Measure X) [IsFiniteMeasure μ] (ha : Splittable μ) :
    ∃ C : ℝ → Set X, ∃ hC : ∀ r, MeasurableSet (C r),
      (∀ r, r ≤ 1/2 → C r = ∅) ∧ (∀ r, 3/4 < r → C r = Set.univ) ∧
      Continuous (fun r => ofSet μ (hC r)) := by
  let s : Set (EventMeasureAlgebra μ) := maxChain (· ≤ ·)
  have hs : IsMaxChain (· ≤ ·) s := maxChain_spec
  let t (r : ℝ) := min (max (4*r-2) 0) 1 * μ.real univ
  have ht : Continuous t := by unfold t; fun_prop
  have pick (r : ℝ) : ∃ C : Set X, ∃ hC : MeasurableSet C,
      (r ≤ 1/2 → C = ∅) ∧ (3/4 < r → C = univ) ∧
      ofSet μ hC ∈ s ∧ eventMass (ofSet μ hC) = t r := by
    by_cases hl : r ≤ 1/2
    · refine ⟨∅,MeasurableSet.empty,fun _ => rfl, fun h => False.elim (by linarith),?_,?_⟩
      · rw [ofSet_bot]
        exact hs.bot_mem
      · rw [ofSet_bot,eventMass_bot]
        simp only [t,max_eq_right (show 4*r-2 ≤ 0 by linarith),min_eq_left zero_le_one,zero_mul]
    by_cases hh : 3/4 < r
    · refine ⟨univ,MeasurableSet.univ,fun h => False.elim (hl h),fun _ => rfl,?_,?_⟩
      · rw [ofSet_top]
        exact hs.top_mem
      · rw [eventMass_ofSet]
        simp only [t,min_eq_right (show 1 ≤ max (4*r-2) 0 from
          (show 1 ≤ 4*r-2 by linarith).trans (le_max_left _ _)),one_mul]
    have h0 : 0 ≤ t r :=
      mul_nonneg (le_min (le_max_right _ _) zero_le_one) measureReal_nonneg
    have h1 : t r ≤ μ.real univ :=
      mul_le_of_le_one_left measureReal_nonneg (min_le_right _ _)
    obtain ⟨a,hma,hmt⟩ := chain_realizes ha hs h0 h1
    obtain ⟨C,hC,rfl⟩ := event_ofSet_exists a
    exact ⟨C,hC,fun h => (hl h).elim,fun h => (hh h).elim,hma,hmt⟩
  choose C hC h0 h1 hc he using pick
  refine ⟨C,hC,h0,h1,Metric.continuous_iff.mpr ?_⟩
  intro x ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp ht x ε hε
  refine ⟨δ,hδ,fun y hy => ?_⟩
  rw [event_dist_chain hs.1 (hc y) (hc x),he,he]
  exact h y hy

#print axioms event_dist_chain
#print axioms vote_cut
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
