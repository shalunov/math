module
public import IU1183Vote
public import IU1183VoteBound
@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal symmDiff
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open EventMeasureAlgebra
set_option maxHeartbeats 800000
variable {X J : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
open scoped Classical
namespace Vote
variable {I : Type*} {s : Finset I} {C : ℝ → Set X}
variable {f : I → LabelFn X J} {g : (I → ℝ) → LabelFn X J}

/-- Only a finite collection of cut changes can affect a vote on a given face,
independently of the number of possible labels. -/
theorem vote_continuous (d : J) (hC : ∀ r, MeasurableSet (C r))
    (hc : Continuous (fun r => ofSet μ (hC r))) (s : Finset I)
    (hg : ∀ w ∈ MixFace s, ∀ x, (g w).val x = select d (accepts C f w x)) :
    ContinuousOn (fun w => mkLabel μ (g w)) (MixFace s) := by
  intro w hw
  let A (t : Finset I) (z : I → ℝ) := ofSet μ (hC (∑ i ∈ t, z i))
  let E (z : I → ℝ) := ∑ t ∈ s.powerset, dist (A t z) (A t w)
  have hA (t : Finset I) : Continuous (A t) :=
    hc.comp (continuous_finsetSum t fun i _ => continuous_apply i)
  have hE : Continuous E :=
    continuous_finsetSum _ fun t _ => (hA t).dist continuous_const
  have eq : E w = 0 := by simp [E]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (show Tendsto E (𝓝[MixFace s] w) (𝓝 0) by
      simpa only [eq] using (hE.continuousWithinAt (s := MixFace s) (x := w)).tendsto)
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  let D (t : Finset I) := C (∑ i ∈ t, z i) ∆ C (∑ i ∈ t, w i)
  have sub : {x | (g z).val x ≠ (g w).val x} ⊆ ⋃ t ∈ s.powerset, D t := by
    intro x hx
    by_contra hn
    apply hx
    rw [hg z hz,hg w hw]
    apply congrArg (select d)
    funext j
    let t := voters f s x j
    have ht : t ∈ s.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ s)
    have h : x ∉ D t := fun e => hn (mem_iUnion₂.mpr ⟨t,ht,e⟩)
    rw [accepts,accepts,score_sum f hz,score_sum f hw]
    exact propext ⟨fun hx => Classical.byContradiction fun e => h (Or.inl ⟨hx,e⟩),
      fun hx => Classical.byContradiction fun e => h (Or.inr ⟨hx,e⟩)⟩
  change dist (mkLabel μ (g z)) (mkLabel μ (g w)) ≤ E z
  rw [dist_mkLabel]
  exact (measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le s.powerset D).trans_eq
      (Finset.sum_congr rfl fun t _ => (event_dist_ofSet μ (hC _) (hC _)).symm))

theorem vote_error (μ : Measure X) [IsFiniteMeasure μ] (d : J)
    (h0 : ∀ r, r ≤ 1/2 → C r = ∅) (h1 : ∀ r, 3/4 < r → C r = univ)
    {w : I → ℝ} (hw : w ∈ MixFace s) (hg : ∀ x, (g w).val x = select d (accepts C f w x))
    (y : LabelFn X J) (ε : ℝ) (he : ∀ i, 0 < w i → dist (mkLabel μ (f i)) (mkLabel μ y) ≤ ε) :
    dist (mkLabel μ (g w)) (mkLabel μ y) ≤ 4 * ε := by
  refine vote_bound μ s w hw.1 hw.2.2 f (g w) y ?_ ε he
  intro x hx
  rw [hg]
  apply select_eq d h0 hw
  rw [accepts, score_eq f hw, h1 _ hx]
  exact mem_univ x

#print axioms vote_continuous
#print axioms vote_error
end Vote
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
