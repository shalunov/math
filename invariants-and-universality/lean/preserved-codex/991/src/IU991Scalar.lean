import IUPrintedIdealChoice9101

/-! Theorem 9.9.1, (1) → (2), InvariantChoice.tex lines 2460–2465.
The predicates and the countability of label atoms are those of the
public StructuralCollision development. -/
namespace InvariantsUniversality.StructuralCollision
open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

theorem scalar_implies_conditional {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (π : Measure (X × Y)) [IsProbabilityMeasure π] (h : ScalarCollisionSafe π) :
    ConditionalAtomsSafe π := by
  intro g hg
  -- The mass of each label is jointly Borel in the input and the label.
  have hm : Measurable (fun p : X × ℝ => π.condKernel p.1 (g ⁻¹' {p.2})) := by
    let K : Kernel (X × ℝ) Y := π.condKernel.comap Prod.fst measurable_fst
    have hEq : MeasurableSet {q : (X × ℝ) × Y | g q.2 = q.1.2} :=
      measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst.snd
    exact Kernel.measurable_kernel_prodMk_left (κ := K) hEq
  -- Padding the partial enumeration with zero makes each label total.
  let P : Set (X × ℝ) :=
    {p | 0 < π.condKernel p.1 (g ⁻¹' {p.2})} ∪ {p | p.2 = 0}
  have hP : MeasurableSet P :=
    (measurableSet_lt measurable_const hm).union (measurableSet_eq_fun measurable_snd measurable_const)
  have hcount (x : X) : {z | (x, z) ∈ P}.Countable :=
    (realAtoms_countable (π.condKernel x) hg).union (countable_singleton 0)
  obtain ⟨e, he, henum⟩ := LusinNovikov.exists_total_borel_enumerator hP hcount
    (fun _ => ⟨0, Or.inr rfl⟩)
  -- Each Borel label has zero conditional mass of bad matches almost
  -- everywhere. Intersect the countably many full-measure domains.
  let bad (n : ℕ) : Set (X × Y) := {p | e n p.1 = g p.2 ∧
    e n p.1 ∉ realAtoms π.fst (e n) ∩ realAtoms π.snd g}
  have hbad (n : ℕ) : ∀ᵐ x ∂π.fst, ∀ᵐ y ∂π.condKernel x, (x, y) ∉ bad n := by
    have hb : ∀ᵐ p ∂(π.fst ⊗ₘ π.condKernel), p ∉ bad n := by
      rw [π.disintegrate π.condKernel]
      exact measure_eq_zero_iff_ae_notMem.mp (h (e n) g (he n) hg)
    exact Measure.ae_ae_of_ae_compProd hb
  filter_upwards [ae_all_iff.mpr hbad] with x hx z hz
  obtain ⟨n, hn⟩ := (henum x z).mp (Or.inl hz)
  by_contra hnot
  apply (ne_of_gt hz)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hx n] with y hy hgy
  change g y = z at hgy
  exact hy ⟨hn.trans hgy.symm, fun hc => hnot (hn ▸ hc.2)⟩

#print axioms scalar_implies_conditional

end InvariantsUniversality.StructuralCollision
