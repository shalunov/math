import IU234DensityIdeal

/-! Both actual graph inputs and the normalized metrics. -/
open Set Filter Topology Function
open InvariantsUniversality.PrimeExtension InvariantsUniversality.Resampling
open scoped Classical
noncomputable section
namespace IU234.Direct

theorem cost_pos (w : Weights) (x y : Tape) (i : ℕ) : 0 ≤ cost w x y i := by
  unfold cost
  split
  · exact le_rfl
  · exact (w.pos i).le

theorem weight_equiv (w : Weights) : Equivalence (Ew w) := by
  constructor
  · intro x
    have e : cost w x x = fun _ => 0 := by funext i; simp [cost]
    unfold Ew
    rw [e]
    exact summable_zero
  · intro x y h
    have e : cost w y x = cost w x y := by funext i; simp only [cost,eq_comm]
    unfold Ew
    rw [e]
    exact h
  · intro x y z a b
    apply Summable.of_nonneg_of_le (cost_pos w x z) _ (Summable.add a b)
    intro i
    by_cases h : x i = y i
    · simp [cost,h]
    · have pos := (w.pos i).le
      have nz := cost_pos w y z i
      change cost w x z i ≤ cost w x y i + cost w y z i
      apply le_trans _ (le_add_of_nonneg_right nz)
      unfold cost
      rw [ite_eq_right h]
      split
      · exact pos
      · exact le_rfl

def level (w : Weights) (m : ℕ) : Set (Tape × Tape) :=
  ⋂ n : ℕ, {p | (∑ i ∈ Finset.range n, cost w p.1 p.2 i) ≤ (m : ℝ)}

theorem closed_level (w : Weights) (m : ℕ) : IsClosed (level w m) := by
  apply isClosed_iInter
  intro n
  apply isClosed_le _ continuous_const
  apply continuous_finsetSum
  intro i _
  have h : Continuous (fun z : Bool × Bool => if z.1 = z.2 then (0:ℝ) else w.w i) :=
    continuous_of_discreteTopology
  have v : Continuous (fun p : Tape × Tape => (p.1 i,p.2 i)) :=
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  exact h.comp v

theorem weight_sigma (w : Weights) : PrimeSigma 2 {p : Tape × Tape | Ew w p.1 p.2} := by
  have eq : {p : Tape × Tape | Ew w p.1 p.2} = ⋃ m, level w m := by
    ext p
    change Summable (cost w p.1 p.2) ↔ _
    simp only [level,mem_iUnion,mem_iInter,mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨m,hm⟩ := exists_nat_gt (∑' i, cost w p.1 p.2 i)
      exact ⟨m,fun n => (h.sum_le_tsum (Finset.range n)
        (fun i _ => cost_pos _ _ _ i)).trans hm.le⟩
    · rintro ⟨m,h⟩
      exact summable_of_sum_range_le (cost_pos _ _ _) h
  rw [eq]
  have lt : (1 : Ordinal.{0}) < 2 := by exact_mod_cast (show (1:ℕ) < 2 by decide)
  simpa only [compl_compl] using PrimeSigma.countableUnion 2 (fun _ => 1)
    (fun m => (level w m)ᶜ) (fun _ => le_rfl) (fun _ => lt)
    (fun m => PrimeSigma.openSet _ _ (closed_level w m).isOpen_compl)

theorem measurable_blocks : Measurable blocks :=
  Measurable.of_eval fun k => Measurable.of_eval fun i => measurable_pi_apply (2^k - 1 + i.val)

theorem density_borel : MeasurableSet {p : Tape × Tape | Ed p.1 p.2} := by
  let f (n : ℕ) (p : Tape × Tape) := Placement.tally p.1 p.2 n / (n:ℝ)
  have mf (n : ℕ) : Measurable (f n) := by
    have ct : Continuous (fun p : Tape × Tape => Placement.tally p.1 p.2 n) := by
      unfold Placement.tally
      apply continuous_finsetSum
      intro i _
      have a : Continuous (fun q : Bool × Bool => if q.1 ≠ q.2 then (1:ℝ) else 0) :=
        continuous_of_discreteTopology
      have v : Continuous (fun p : Tape × Tape => (p.1 i,p.2 i)) :=
        ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
      exact a.comp v
    exact (ct.div_const _).measurable
  have eq : {p : Tape × Tape | Ed p.1 p.2} =
      {p | Tendsto (fun k => f k p) atTop (𝓝 0)} := by
    ext p
    exact Placement.Ed_tally p.1 p.2
  rw [eq]
  exact measurableSet_tendsto _ mf

theorem gap (k : ℕ) (x y : Word k) (ne : x ≠ y) : 1/(2:ℝ)^k ≤ hamming k x y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have h : 1 ≤ (Finset.univ.filter fun j => x j ≠ y j).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem triangle (k : ℕ) (x y z : Word k) :
    hamming k x z ≤ hamming k x y + hamming k y z := by
  have inc : (Finset.univ.filter fun i => x i ≠ z i) ⊆
      (Finset.univ.filter fun i => x i ≠ y i) ∪ (Finset.univ.filter fun i => y i ≠ z i) := by
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and] at *
    exact or_iff_not_imp_left.mpr fun h he => hi ((not_not.mp h).trans he)
  unfold hamming
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_card inc).trans (Finset.card_union_le _ _)

@[instance_reducible] def metric (k : ℕ) : MetricSpace (Word k) :=
  MetricSpace.ofDistTopology (hamming k) (fun x => by simp [hamming])
    (fun x y => by simp only [hamming,ne_comm]) (triangle k)
    (fun s => by
      refine ⟨fun _ x hx => ⟨1/(2:ℝ)^k,by positivity,fun y hy => ?_⟩,fun _ => isOpen_discrete _⟩
      have e : x = y := by_contra fun h => (not_le.mpr hy) (gap k x y h)
      exact e ▸ hx)
    (fun x y h => by
      by_contra hn
      have a := gap k x y hn
      rw [h] at a
      exact (not_le.mpr (by positivity)) a)

def graphs : Placement.GraphInputs where
  harmonicEquivalence := weight_equiv harmonic
  harmonicRank := weight_sigma harmonic
  densityBorel := density_borel
  met := metric
  normalized := fun _ _ _ => rfl
  polish := fun k => inferInstanceAs (PolishSpace (Word k))
  borel := fun k => inferInstanceAs (BorelSpace (Word k))
  measurable := measurable_blocks

end IU234.Direct
