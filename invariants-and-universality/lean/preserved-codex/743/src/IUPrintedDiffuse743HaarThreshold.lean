import IUPrintedDiffuse743HaarSystems

/-! Corollary 7.4.3, bridge.tex lines 564–566 and 575. Each necessity
argument applies the preceding theorem's actual Borel prefix tests.
Sufficiency is the restriction of the accepted all-systems theorem. -/

open Set Ordinal
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SharpCommonLaw742

namespace InvariantsUniversality.Transport.Diffuse743

noncomputable section

universe v w
variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]

/-- Separate arbitrary nonempty analytic targets. Restricting all
experiments to Haar preserves the sharp iff and every cut obstruction. -/
theorem printed_two_diffuse_marginals_haar_7_4_3
    {a b : Ordinal.{0}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) (hb : 0 < b) (hba : b ≤ a)
    (P : Setoid A) (L : Setoid Z)
    (src : Chapter1.Reduces (FS M.L a).rel P.r ∧ Chapter1.Reduces P.r (FS M.L a).rel)
    (copy : Chapter1.Reduces (FS M.L b).rel L.r ∧ Chapter1.Reduces L.r (FS M.L b).rel)
    {I : Type v} [Countable I] [Nonempty I]
    (Y : I → Type w) [∀ i, MeasurableSpace (Y i)] [∀ i, StandardBorelSpace (Y i)]
    [∀ i, Nonempty (Y i)] (H : ∀ i, Setoid (Y i)) (hA : ∀ i, AnalyticBorelGraph (H i).r) :
    (AllHaarSystemsHaveJointOptimum Y H P L ↔
      ¬ Chapter1.Reduces (FS M.L (badCutThreshold a b)).rel
        (ProductComparator (fun i => (H i).r))) ∧
    (¬ AllHaarSystemsHaveJointOptimum Y H P L ↔
      ∃ j : I → Ordinal.{0}, (∀ i, j i ≤ badCutThreshold a b) ∧
        Chapter1.cut j univ = badCutThreshold a b ∧
        ∀ i, Chapter1.Reduces (IntervalCode M.L (j i)).rel (H i).r) := by
  have full := printed_sharp_simultaneous_optimization_7_4_2_in_any_presentations
    M hc hb hba P L src copy Y H hA
  suffices same : AllHaarSystemsHaveJointOptimum Y H P L ↔
      AllOriginalSystemsHaveJointOptimum Y H P L by
    rw [same]
    exact full
  refine ⟨?_,fun h f E _ c => h f E c⟩
  intro hHaar
  by_contra hno
  obtain ⟨j,hj,hcut,hRead⟩ := full.2.mp hno
  have hta : badCutThreshold a b ≤ a := (badCutThreshold_mem (a := a) hb).1
  have hja (i : I) : j i ≤ a := (hj i).trans hta
  choose f mf hf using fun i => (actual_initial_interval_equiv M (hja i)).2.trans (hRead i)
  let _ : Countable (Rank a) := hc
  let _ : StandardBorelSpace (ActualDiagram M) := diagramStandard (printedDiagramSpec M.schedule)
  let obs : Observation Y H (actualRawPrefixSetoid M hc a) :=
    ⟨f,mf,fun i x y h => (hf i x y).mp
      ((actualPrefixChain M).decreasing (hja i) le_rfl h)⟩
  let B (i : I) := actualRawPrefixSetoid M hc (j i)
  have hB (i : I) : MeasurableSet {p : ActualDiagram M × ActualDiagram M | (B i).r p.1 p.2} :=
    prefixBorel M.L hc (printedDiagramSpec M.schedule) (j i)
  have hreflect (i : I) (x y : ActualDiagram M)
      (h : (H i).r (obs.eval i x) (obs.eval i y)) : (B i).r x y := (hf i x y).mpr h
  obtain ⟨r⟩ := nonemptyLawCopyOfReduces
    (actual_top_bireductions_to_presentation M hc (hb.trans_le hba) P src).2
  obtain ⟨s⟩ := nonemptyLawCopyOfReduces
    (show Chapter1.Reduces (actualFSSetoid M.L b).r L.r from copy.1)
  have opt := haarOptimumAlong_of_reductions r s obs (hHaar (pullOriginalObservation r obs))
  exact no_copy_in_actual_critical_prefix_joint_fibre M hc hb hba j hj hcut
    (haarOptimumAlong_forces_joint_prefix obs B hB hreflect opt)

/-- The same sharp Haar threshold for one shared analytic observation.
One cut and one actual test are repeated across the family. -/
theorem printed_two_diffuse_marginals_one_shared_haar_7_4_3
    {a b : Ordinal.{0}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) (hb : 0 < b) (hba : b ≤ a)
    (P : Setoid A) (L : Setoid Z)
    (src : Chapter1.Reduces (FS M.L a).rel P.r ∧ Chapter1.Reduces P.r (FS M.L a).rel)
    (copy : Chapter1.Reduces (FS M.L b).rel L.r ∧ Chapter1.Reduces L.r (FS M.L b).rel)
    {I : Type v} [Countable I] [Nonempty I]
    {Y : Type w} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (H : Setoid Y) (hA : AnalyticBorelGraph H.r) :
    AllHaarSystemsHaveOneSharedOptimum P L H I ↔
      ¬ Chapter1.Reduces (FS M.L (badCutThreshold a b)).rel H.r := by
  constructor
  · intro hHaar hRed
    let t := badCutThreshold a b
    have ht : 0 < t := badCutThreshold_pos hb hba
    have hta : t ≤ a := (badCutThreshold_mem (a := a) hb).1
    have down : Chapter1.Reduces (ActualPrefix M t) (FS M.L t).rel := (M.initial t ht hta).2
    obtain ⟨f,mf,hf⟩ := down.trans hRed
    let D := actualRawPrefixSetoid M hc a
    let f₀ : Observation (fun _ : Unit => Y) (fun _ => H) D :=
      ⟨fun _ => f,fun _ => mf,fun _ x y h => (hf x y).mp
        ((actualPrefixChain M).decreasing hta le_rfl h)⟩
    let obs := repeatOneControl (I := I) H f₀
    let B (_ : I) := actualRawPrefixSetoid M hc t
    have hB (i : I) : MeasurableSet {p : ActualDiagram M × ActualDiagram M | (B i).r p.1 p.2} :=
      prefixBorel M.L hc (printedDiagramSpec M.schedule) t
    have hreflect (i : I) (x y : ActualDiagram M)
        (h : H.r (obs.eval i x) (obs.eval i y)) : (B i).r x y := (hf x y).mpr h
    let _ : Countable (Rank a) := hc
    let _ : StandardBorelSpace (ActualDiagram M) := diagramStandard (printedDiagramSpec M.schedule)
    obtain ⟨r⟩ := nonemptyLawCopyOfReduces
      (actual_top_bireductions_to_presentation M hc (hb.trans_le hba) P src).2
    obtain ⟨s⟩ := nonemptyLawCopyOfReduces
      (show Chapter1.Reduces (actualFSSetoid M.L b).r L.r from copy.1)
    have opt := haarOptimumAlong_of_reductions r s obs (hHaar (pullOriginalObservation r f₀))
    have hj : ∀ _ : I, t ≤ t := fun _ => le_rfl
    have hcut : Chapter1.cut (fun _ : I => t) univ = t := by
      apply le_antisymm (Chapter1.cut_le_height hj univ)
      let i₀ : I := Classical.choice (inferInstance : Nonempty I)
      exact Chapter1.le_cut hj (show i₀ ∈ (univ : Set I) from trivial)
    exact no_copy_in_actual_critical_prefix_joint_fibre M hc hb hba (fun _ : I => t)
      hj hcut (haarOptimumAlong_forces_joint_prefix obs B hB hreflect opt)
  · intro hNo f E _ c
    exact (printed_sharp_simultaneous_optimization_one_shared_7_4_2_in_any_presentations
      (I := I) M hc hb hba P L src copy H hA).mpr hNo f E c

end

#print axioms printed_two_diffuse_marginals_haar_7_4_3
#print axioms printed_two_diffuse_marginals_one_shared_haar_7_4_3

end InvariantsUniversality.Transport.Diffuse743
