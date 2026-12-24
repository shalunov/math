import IUBorelCategoryStock
import Mathlib.Analysis.SpecificLimits.Basic

namespace InvariantsUniversality.BorelCategory
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section
universe u v
variable {X : Type u} [MeasurableSpace X]

def firstIndex (V : ℕ→Set X) (d : X→ℕ) (x : X) : ℕ :=
  if h : ∃ n,x∈V n then Nat.find h else d x

omit [MeasurableSpace X] in
theorem firstIndex_hits (V : ℕ→Set X) (d : X→ℕ) {x : X} (h : ∃ n,x∈V n) :
    x∈V (firstIndex V d x) := by
  rw [firstIndex,dite_eq_left h]
  exact Nat.find_spec h

theorem firstIndex_measurable (V : ℕ→Set X) (hV : ∀ n,MeasurableSet (V n))
    (d : X→ℕ) (hd : Measurable d) : Measurable (firstIndex V d) := by
  apply measurable_to_countable'
  intro n
  have he : (firstIndex V d) ⁻¹' {n} =
      (V n ∩ ⋂ j : Fin n,(V j.val)ᶜ) ∪ ((⋃ j,V j)ᶜ ∩ d ⁻¹' {n}) := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_union,mem_inter_iff,mem_iInter,mem_compl_iff,
      mem_iUnion]
    by_cases h : ∃ j,x∈V j
    · rw [firstIndex,dite_eq_left h]
      simp only [h,not_true_eq_false,false_and,or_false]
      constructor
      · rintro rfl
        exact ⟨Nat.find_spec h,fun j=>Nat.find_min h j.isLt⟩
      · rintro ⟨hn,hn'⟩
        apply le_antisymm (Nat.find_min' h hn)
        by_contra! hh
        exact hn' ⟨_,hh⟩ (Nat.find_spec h)
    · rw [firstIndex,dite_eq_right h]
      simp [h,show x∉V n from fun hn=>h ⟨n,hn⟩]
  rw [he]
  exact ((hV n).inter (MeasurableSet.iInter fun j : Fin n=>(hV j.val).compl)).union
    ((MeasurableSet.iUnion hV).compl.inter (hd (measurableSet_singleton n)))

variable {Y : Type v} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
  [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]

def selectorRadius (n : ℕ) : ℝ := (1/2)^n

theorem selectorRadius_pos (n : ℕ) : 0<selectorRadius n := by unfold selectorRadius; positivity

omit [SecondCountableTopology Y] in
/-- A Borel selector agrees on an arbitrary domain where the open-hit
oracle is correct. Outside that domain the centers still converge,
because a failed query retains the previous center. -/
theorem relative_closed_selector (A : Set X) (K : X→Set Y) (hK : ∀ x∈A,IsClosed (K x))
    (hN : ∀ x∈A,(K x).Nonempty) (B : ℕ→ℕ→Set X) (hB : ∀ n i,MeasurableSet (B n i))
    (e : ℕ→Y) (he : Dense (range e))
    (hHit : ∀ x∈A,∀ n i,x∈B n i ↔ (Metric.ball (e i) (selectorRadius n)∩K x).Nonempty) :
    ∃ f : X→Y,Measurable f ∧ ∀ x∈A,f x∈K x := by
  let state : ℕ→X→ℕ := Nat.rec (firstIndex (B 0) (fun _=>0))
    (fun n p=>firstIndex
      (fun i=>B (n+1) i ∩ {x | dist (e (p x)) (e i)<selectorRadius n+selectorRadius (n+1)}) p)
  have hm (n : ℕ) : Measurable (state n) := by
    induction n with
    | zero=>exact firstIndex_measurable _ (hB 0) _ measurable_const
    | succ n ih=>
      apply firstIndex_measurable _ _ _ ih
      intro i
      exact (hB _ i).inter (measurableSet_lt
        ((measurable_of_countable (fun j : ℕ=>dist (e j) (e i))).comp ih) measurable_const)
  let ctr (n : ℕ) (x : X) := e (state n x)
  have hStep (n : ℕ) (x : X) :
      dist (ctr n x) (ctr (n+1) x) ≤ selectorRadius n+selectorRadius (n+1) := by
    let V (i : ℕ) : Set X :=
      B (n+1) i ∩ {x | dist (ctr n x) (e i)<selectorRadius n+selectorRadius (n+1)}
    by_cases h : ∃ i,x∈V i
    · exact (firstIndex_hits V (state n) h).2.le
    · change dist (ctr n x) (e (firstIndex V (state n) x))≤_
      rw [firstIndex,dite_eq_right h]
      simpa [ctr] using add_nonneg (selectorRadius_pos n).le (selectorRadius_pos (n+1)).le
  have hr : Summable selectorRadius := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hc (x : X) : CauchySeq (fun n=>ctr n x) :=
    cauchySeq_of_dist_le_of_summable _ (fun n=>hStep n x)
      (hr.add ((summable_nat_add_iff 1).mpr hr))
  let f (x : X) := Filter.limUnder atTop (fun n=>ctr n x)
  have hf (x : X) : Tendsto (fun n=>ctr n x) atTop (𝓝 (f x)) := (hc x).tendsto_limUnder
  refine ⟨f,measurable_of_tendsto_metrizable
    (fun n=>(measurable_of_countable e).comp (hm n)) (tendsto_pi_nhds.mpr hf),?_⟩
  intro x hx
  have hGood (n : ℕ) : x∈B n (state n x) := by
    induction n with
    | zero =>
      obtain ⟨y,hy⟩ := hN x hx
      obtain ⟨_,hye,⟨i,rfl⟩⟩ := he.inter_open_nonempty
        (Metric.ball y (selectorRadius 0)) Metric.isOpen_ball
        ⟨y,Metric.mem_ball_self (selectorRadius_pos 0)⟩
      exact firstIndex_hits (B 0) (fun _=>0)
        ⟨i,(hHit x hx 0 i).mpr ⟨y,by simpa only [Metric.mem_ball,dist_comm] using hye,hy⟩⟩
    | succ n ih =>
      obtain ⟨z,hz,hzk⟩ := (hHit x hx n (state n x)).mp ih
      obtain ⟨_,hze,⟨i,rfl⟩⟩ := he.inter_open_nonempty
        (Metric.ball z (selectorRadius (n+1))) Metric.isOpen_ball
        ⟨z,Metric.mem_ball_self (selectorRadius_pos (n+1))⟩
      let V (i : ℕ) : Set X :=
        B (n+1) i ∩ {x | dist (ctr n x) (e i)<selectorRadius n+selectorRadius (n+1)}
      have hi : x∈V i := by
        refine ⟨(hHit x hx (n+1) i).mpr ⟨z,by simpa only [Metric.mem_ball,dist_comm] using hze,hzk⟩,?_⟩
        exact (dist_triangle _ z _).trans_lt (add_lt_add
          (by simpa only [Metric.mem_ball,dist_comm,ctr] using hz) (by simpa only [Metric.mem_ball,dist_comm] using hze))
      exact (firstIndex_hits V (state n) ⟨i,hi⟩).1
  choose z hz hzK using fun n=>(hHit x hx n (state n x)).mp (hGood n)
  have hZ : Tendsto (fun n=>dist (z n) (ctr n x)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _=>dist_nonneg) (fun n=>(Metric.mem_ball.mp (hz n)).le) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact (hK x hx).mem_of_tendsto ((tendsto_iff_of_dist hZ).mpr (hf x)) (Eventually.of_forall hzK)

end
end InvariantsUniversality.BorelCategory

#print axioms InvariantsUniversality.BorelCategory.relative_closed_selector
