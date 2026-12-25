module
public import IU1183MapSpace
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
variable {X J : Type*} [MeasurableSpace X]

/-- Use the eventual label wherever the sequence stabilizes, and the initial
label elsewhere. The exceptional set is measurable even for an incomplete base. -/
theorem LabelFn.stabilize (f : ℕ → LabelFn X J) :
    ∃ g : LabelFn X J, ∀ n : ℕ, {x | (f n).val x ≠ g.val x} ⊆
      ⋃ k : ℕ, {x | (f (k+n)).val x ≠ (f (k+n+1)).val x} := by
  classical
  let S (n : ℕ) := ⋂ k : ℕ, {x | (f (k+n)).val x = (f n).val x}
  have mS (n : ℕ) : MeasurableSet (S n) := by
    apply MeasurableSet.iInter
    intro k
    simpa only [Set.compl_ofPred, not_not] using ((f (k+n)).meas_ne (f n)).compl
  let t (x : X) := if h : ∃ n, x ∈ S n then h.choose else 0
  let g (x : X) := (f (t x)).val x
  have hg (n : ℕ) (x : X) (h : x ∈ S n) : g x = (f n).val x := by
    have he : ∃ n, x ∈ S n := ⟨n,h⟩
    have ht : x ∈ S (t x) := by
      unfold t
      rw [dite_eq_left he]
      exact he.choose_spec
    change (f (t x)).val x = _
    have h₁ : (f (n + t x)).val x = (f (t x)).val x := mem_iInter.mp ht n
    have h₂ : (f (t x + n)).val x = (f n).val x := mem_iInter.mp h (t x)
    rw [Nat.add_comm] at h₁
    exact h₁.symm.trans h₂
  have hct : (range g).Countable := by
    refine (Set.countable_iUnion fun n => (f n).countable).mono ?_
    rintro _ ⟨x,rfl⟩
    exact mem_iUnion.mpr ⟨t x,mem_range_self x⟩
  have hm (j : J) : MeasurableSet {x | g x = j} := by
    have hs : {x | g x = j} = (⋃ n, S n ∩ {x | (f n).val x = j}) ∪
        ((⋃ n, S n)ᶜ ∩ {x | (f 0).val x = j}) := by
      ext x
      by_cases h : ∃ n, x ∈ S n
      · constructor
        · intro hx
          obtain ⟨n,hn⟩ := h
          exact Or.inl (mem_iUnion.mpr ⟨n,hn,(hg n x hn).symm.trans hx⟩)
        · rintro (hx | hx)
          · obtain ⟨n,hn,hj⟩ := mem_iUnion.mp hx
            exact (hg n x hn).trans hj
          · exact (hx.1 (mem_iUnion.mpr h)).elim
      · have ht : t x = 0 := dite_eq_right h
        constructor
        · intro hx
          exact Or.inr ⟨fun he => h (mem_iUnion.mp he),by simpa only [g,ht,mem_ofPred_eq] using hx⟩
        · rintro (hx | hx)
          · obtain ⟨n,hn,_⟩ := mem_iUnion.mp hx
            exact (h ⟨n,hn⟩).elim
          · simpa only [g,ht,mem_ofPred_eq] using hx.2
    rw [hs]
    exact (MeasurableSet.iUnion fun n => (mS n).inter ((f n).fiber j)).union
      ((MeasurableSet.iUnion mS).compl.inter ((f 0).fiber j))
  refine ⟨⟨g,hct,hm⟩,?_⟩
  intro n x hx
  by_contra he
  apply hx
  refine (hg n x (mem_iInter.mpr ?_)).symm
  intro k
  change (f (k+n)).val x = (f n).val x
  induction k with
  | zero => rw [zero_add]
  | succ k ih =>
    rw [Nat.succ_add]
    have heq : (f (k+n)).val x = (f (k+n+1)).val x :=
      Classical.byContradiction fun hn => he (mem_iUnion.mpr ⟨k,hn⟩)
    exact heq.symm.trans ih

/-- Completeness for arbitrary discrete labels and finite base measure.
The controlled sequence changes on a summable sequence of events. -/
theorem mapSpace_complete (μ : Measure X) [IsFiniteMeasure μ] (J : Type*) :
    CompleteSpace (MapSpace μ J) := by
  refine Metric.complete_of_convergent_controlled_sequences
    (fun n => (1/2 : ℝ) ^ n) (fun _ => by positivity) ?_
  intro u hu
  choose f hf using fun n => mkLabel_surj μ J (u n)
  obtain ⟨g,hg⟩ := LabelFn.stabilize f
  refine ⟨mkLabel μ g,?_⟩
  let B (k : ℕ) := ENNReal.ofReal ((1/2 : ℝ) ^ k)
  have hsum : Summable (fun k : ℕ => (1/2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hlim := ENNReal.tendsto_sum_nat_add B hsum.tsum_ofReal_ne_top
  have hstep (k : ℕ) : μ {x | (f k).val x ≠ (f (k+1)).val x} ≤ B k := by
    have h := hu k k (k+1) le_rfl (Nat.le_succ _)
    rw [← hf k,← hf (k+1),dist_mkLabel] at h
    exact le_trans (le_of_eq (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm)
      (ENNReal.ofReal_le_ofReal h.le)
  have hzero : Tendsto (fun n => μ {x | (f n).val x ≠ g.val x}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) (fun n => ?_)
    exact le_trans (measure_mono (hg n))
      ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => hstep (k+n)))
  rw [tendsto_iff_dist_tendsto_zero]
  have hd (n : ℕ) : dist (u n) (mkLabel μ g) = (μ {x | (f n).val x ≠ g.val x}).toReal := by
    rw [← hf n]
    rfl
  simp_rw [hd]
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero

#print axioms LabelFn.stabilize
#print axioms mapSpace_complete
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
