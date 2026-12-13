module

public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Measure.Real

public section

/-!
# Borel graph tests for Markov kernels on countable sections

Write Aₓ for the vertical section of a relation A at x. Assume each Aₓ is countable,
but do not assume A is jointly Borel. The condition that every Borel function g
has a Borel set of inputs x with g(x) in Aₓ is equivalent to Borel measurability of
x ↦ κ(x, Aₓ) for every Markov kernel κ from the real line to itself.

Measurability uses the usual Borel structures. The kernel values are extended
nonnegative reals, finite and at most one. No base measure or exceptional set
of inputs is involved. The conclusion does not assert that A is Borel.

Adapted from the countable-section part of Left to Solve PR #256565.
Credit: @shalunov. The original reduction also treats other questions not used here.
-/

namespace CountableSections

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Each atom of a real-valued probability kernel occurs at one of countably many
Borel functions. Each function takes the infimum of a truncated rational cut. -/
theorem exists_measurable_atom_cover (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, Measurable (f n)) ∧
      ∀ x y : ℝ, κ x {y} ≠ 0 → ∃ n, f n x = y := by
  classical
  let val (m : ℕ) (p q : ℚ) (x : ℝ) : ℝ :=
    if (p : ℝ) ≤ (κ x).real (Iic (q : ℝ)) then max (-(m : ℝ)) (q : ℝ) else (m : ℝ)
  let cuts (m : ℕ) (p : ℚ) (x : ℝ) := ⨅ q : ℚ, val m p q x
  have measurable_cut (m : ℕ) (p : ℚ) : Measurable (cuts m p) := by
    apply Measurable.iInf
    intro q
    exact Measurable.ite
      (measurableSet_le measurable_const
        (ENNReal.measurable_toReal.comp (κ.measurable_coe measurableSet_Iic)))
      measurable_const measurable_const
  obtain ⟨enum, henum⟩ := exists_surjective_nat (ℕ × ℚ)
  refine ⟨fun n => cuts (enum n).1 (enum n).2, fun n => measurable_cut _ _, ?_⟩
  intro x y hatom
  have hpos : 0 < (κ x).real {y} :=
    ENNReal.toReal_pos hatom (measure_ne_top _ _)
  have hjump : (κ x).real (Iio y) < (κ x).real (Iic y) := by
    rw [← Iio_union_right, measureReal_union (by simp) (measurableSet_singleton y)]
    exact lt_add_of_pos_right _ hpos
  obtain ⟨p, hlo, hhi⟩ := exists_rat_btwn hjump
  obtain ⟨m, hm⟩ := exists_nat_gt (|y|)
  have hupper : y ≤ (m : ℝ) := (le_abs_self _).trans hm.le
  have hlower : -(m : ℝ) ≤ y :=
    (neg_le_neg hm.le).trans (neg_abs_le _)
  obtain ⟨n, hn⟩ := henum (m, p)
  refine ⟨n, ?_⟩
  change cuts (enum n).1 (enum n).2 x = y
  rw [hn]
  change (⨅ q : ℚ, val m p q x) = y
  have hlb (q : ℚ) : y ≤ val m p q x := by
    dsimp only [val]
    split_ifs with h
    · apply le_max_of_le_right
      by_contra! hy
      have hmono : (κ x).real (Iic (q : ℝ)) ≤ (κ x).real (Iio y) :=
        measureReal_mono (fun z hz => lt_of_le_of_lt hz hy)
      exact (h.trans hmono).not_gt hlo
    · exact hupper
  apply le_antisymm _ (le_ciInf hlb)
  by_contra! hlt
  obtain ⟨q, hleft, hright⟩ := exists_rat_btwn hlt
  have hmono : (κ x).real (Iic y) ≤ (κ x).real (Iic (q : ℝ)) :=
    measureReal_mono (Iic_subset_Iic.mpr hleft.le)
  have heq : val m p q x = (q : ℝ) := by
    simp only [val, if_pos (hhi.le.trans hmono), max_eq_right (hlower.trans hleft.le)]
  have hbdd : BddBelow (range (fun z : ℚ => val m p z x)) :=
    ⟨y, by rintro z ⟨q, rfl⟩; exact hlb q⟩
  exact (heq ▸ ciInf_le hbdd q).not_gt hright

/-- A relation with countable vertical sections passing the graph tests admits,
for each kernel, a jointly Borel inner representative with pointwise-null remainder. -/
theorem borel_subrepresentative {A : Set (ℝ × ℝ)}
    (hc : ∀ x : ℝ, {y : ℝ | (x, y) ∈ A}.Countable)
    (hgraph : ∀ g : ℝ → ℝ, Measurable g → MeasurableSet {x : ℝ | (x, g x) ∈ A})
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] :
    ∃ B : Set (ℝ × ℝ), MeasurableSet B ∧ B ⊆ A ∧
      ∀ x : ℝ, κ x {y : ℝ | (x, y) ∈ A \ B} = 0 := by
  classical
  obtain ⟨f, hf, hcover⟩ := exists_measurable_atom_cover κ
  let B : Set (ℝ × ℝ) := ⋃ n : ℕ,
    {p : ℝ × ℝ | (p.1, f n p.1) ∈ A} ∩ {p : ℝ × ℝ | p.2 = f n p.1}
  have hB : MeasurableSet B := by
    refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
    · exact measurable_fst (hgraph (f n) (hf n))
    · exact measurableSet_eq_fun measurable_snd ((hf n).comp measurable_fst)
  have hmem (x y : ℝ) : (x, y) ∈ B ↔ ∃ n, (x, f n x) ∈ A ∧ y = f n x := by
    simp only [B, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨B,hB,?_,?_⟩
  · rintro ⟨x,y⟩ hy
    obtain ⟨n,hn,rfl⟩ := (hmem x y).mp hy
    exact hn
  · intro x
    let D := {y : ℝ | (x, y) ∈ A} \ (Prod.mk x ⁻¹' B)
    have hD : D.Countable := (hc x).mono Set.sdiff_subset
    change κ x D = 0
    rw [← Set.biUnion_of_singleton D, measure_biUnion_null_iff hD]
    intro y hy
    by_contra h
    obtain ⟨n,hn⟩ := hcover x y h
    exact hy.2 ((hmem x y).2 ⟨n, hn.symm ▸ hy.1, hn.symm⟩)

/-- On countable sections, graph tests suffice for every probability kernel. -/
theorem kernel_tests_of_graph_tests {A : Set (ℝ × ℝ)}
    (hc : ∀ x : ℝ, {y : ℝ | (x, y) ∈ A}.Countable)
    (hgraph : ∀ g : ℝ → ℝ, Measurable g → MeasurableSet {x : ℝ | (x, g x) ∈ A})
    (κ : Kernel ℝ ℝ) (hκ : IsMarkovKernel κ) :
    Measurable fun x : ℝ => κ x {y : ℝ | (x, y) ∈ A} := by
  obtain ⟨B,hB,hBA,hnull⟩ := borel_subrepresentative hc hgraph κ
  have heq (x : ℝ) : κ x (Prod.mk x ⁻¹' B) = κ x {y : ℝ | (x, y) ∈ A} :=
    measure_eq_measure_of_null_sdiff (fun _ hy => hBA hy) (hnull x)
  simpa only [heq] using (Kernel.measurable_kernel_prodMk_left (κ := κ) hB)

/-- Deterministic kernels give the graph tests for sets with measurable sections. -/
theorem graph_tests_of_kernel_tests {A : Set (ℝ × ℝ)}
    (hs : ∀ x : ℝ, MeasurableSet {y : ℝ | (x, y) ∈ A})
    (h : ∀ κ : Kernel ℝ ℝ, IsMarkovKernel κ →
      Measurable fun x : ℝ => κ x {y : ℝ | (x, y) ∈ A}) :
    ∀ g : ℝ → ℝ, Measurable g → MeasurableSet {x : ℝ | (x, g x) ∈ A} := by
  classical
  intro g hg
  let κ := Kernel.deterministic g hg
  have heq : {x : ℝ | (x, g x) ∈ A} =
      (fun x : ℝ => κ x {y : ℝ | (x, y) ∈ A}) ⁻¹' {1} := by
    ext x
    change (x, g x) ∈ A ↔ κ x {y : ℝ | (x, y) ∈ A} = 1
    rw [Kernel.deterministic_apply' hg x (hs x)]
    by_cases hmem : (x, g x) ∈ A <;> simp [Set.indicator, hmem]
  rw [heq]
  exact (h κ inferInstance) (measurableSet_singleton _)

/-- For a relation with countable vertical sections, the preimage along every
Borel graph is Borel if and only if every Borel probability kernel assigns
a Borel measurable mass to the varying section. -/
theorem graph_iff_kernel_of_countable {A : Set (ℝ × ℝ)}
    (hc : ∀ x : ℝ, {y : ℝ | (x, y) ∈ A}.Countable) :
    (∀ g : ℝ → ℝ, Measurable g → MeasurableSet {x : ℝ | (x, g x) ∈ A}) ↔
    (∀ κ : Kernel ℝ ℝ, IsMarkovKernel κ →
      Measurable fun x : ℝ => κ x {y : ℝ | (x, y) ∈ A}) := by
  exact ⟨kernel_tests_of_graph_tests hc,
    graph_tests_of_kernel_tests (fun x => (hc x).measurableSet)⟩

end CountableSections
