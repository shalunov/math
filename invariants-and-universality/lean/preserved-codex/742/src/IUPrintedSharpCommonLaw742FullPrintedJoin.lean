import IUPrintedSharpCommonLaw742OneSharedControlCopy

/-! Original Theorem 7.4.2, sharp simultaneous optimization,
including separate analytic controls and one genuinely shared control. -/

open Set Function Ordinal MeasureTheory MeasurableSpace
open scoped Classical
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.SharpCommonLaw742

noncomputable section

universe v w

/-- The converse for separate controls, only using the actual printed
Haar witnesses on Borel prefixes. -/
theorem threshold_excluded_of_all_original_joint_optima {a b : Ordinal.{0}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a))
    (hb : 0 < b) (hba : b ≤ a)
    {I : Type v} [Countable I] [Nonempty I]
    (Y : I → Type w) [∀ i, MeasurableSpace (Y i)] [∀ i, StandardBorelSpace (Y i)]
    (H : ∀ i, Setoid (Y i)) (hA : ∀ i, AnalyticBorelGraph (H i).r)
    (hAll : AllOriginalSystemsHaveJointOptimum Y H
      (actualRawPrefixSetoid M hc a) (actualFSSetoid M.L b)) :
    ¬ Chapter1.Reduces (FS M.L (badCutThreshold a b)).rel
      (ProductComparator (fun i => (H i).r)) := by
  intro hRed
  let t := badCutThreshold a b
  have ht : 0 < t := badCutThreshold_pos hb hba
  have hta : t ≤ a := (badCutThreshold_mem (a := a) hb).1
  obtain ⟨j,hj,hcut,hRead⟩ := (actual_same_ladder_subheight_product_cut M hc ht hta
    (fun i => (H i).r) (fun i => (H i).iseqv) hA).1 hRed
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
  refine not_all_original_joint_optima_of_no_joint_prefix_fibre
    (L := lawLift (actualFSSetoid M.L b)) obs B hB hreflect ?_ ?_
  · rintro ⟨r,hr⟩
    exact no_copy_in_actual_critical_prefix_joint_fibre M hc hb hba j hj hcut
      ⟨lowerLawCopy r, fun i x y => hr i (.up x) (.up y)⟩
  · exact fun g E h => jointFixedOptimal_lawLift_iff.mpr (hAll g E h)

/-- The original separate-target theorem and its exact cut-vector
obstruction, both at t(a,b) on the same ladder. -/
theorem printed_sharp_simultaneous_optimization_7_4_2 {a b : Ordinal.{0}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a))
    (hb : 0 < b) (hba : b ≤ a)
    {I : Type v} [Countable I] [Nonempty I]
    (Y : I → Type w) [∀ i, MeasurableSpace (Y i)] [∀ i, StandardBorelSpace (Y i)]
    [∀ i, Nonempty (Y i)] (H : ∀ i, Setoid (Y i)) (hA : ∀ i, AnalyticBorelGraph (H i).r) :
    (AllOriginalSystemsHaveJointOptimum Y H
      (actualRawPrefixSetoid M hc a) (actualFSSetoid M.L b) ↔
        ¬ Chapter1.Reduces (FS M.L (badCutThreshold a b)).rel
          (ProductComparator (fun i => (H i).r))) ∧
    (¬ AllOriginalSystemsHaveJointOptimum Y H
      (actualRawPrefixSetoid M hc a) (actualFSSetoid M.L b) ↔
        ∃ j : I → Ordinal.{0}, (∀ i, j i ≤ badCutThreshold a b) ∧
          Chapter1.cut j univ = badCutThreshold a b ∧
          ∀ i, Chapter1.Reduces (IntervalCode M.L (j i)).rel (H i).r) := by
  have hMain :
      AllOriginalSystemsHaveJointOptimum Y H
        (actualRawPrefixSetoid M hc a) (actualFSSetoid M.L b) ↔
      ¬ Chapter1.Reduces (FS M.L (badCutThreshold a b)).rel
        (ProductComparator (fun i => (H i).r)) :=
    ⟨threshold_excluded_of_all_original_joint_optima M hc hb hba Y H hA,
      all_original_joint_optima_of_actual_threshold_exclusion M hc hb hba Y H hA⟩
  refine ⟨hMain, ?_⟩
  rw [hMain, not_not]
  exact actual_same_ladder_subheight_product_cut M hc (badCutThreshold_pos hb hba)
    (badCutThreshold_mem (a := a) hb).1 (fun i => (H i).r) (fun i => (H i).iseqv) hA

/-- A product with exactly one observation coordinate has the same
comparison as that one target. This is not used for repeated
independent observations. -/
theorem single_control_target_projection {Y : Type w} [MeasurableSpace Y]
    (H : Setoid Y) :
    Chapter1.Reduces (ProductComparator (fun _ : Unit => H.r)) H.r := by
  refine ⟨fun x => x (), measurable_pi_apply (), fun x y => ?_⟩
  exact ⟨fun h => h (), fun h i => by cases i; exact h⟩

/-- One actual shared observation, with any nonempty countable family
of original experiments. Its sharp threshold is the single target
H, rather than an independently varying product of copies of H. -/
theorem printed_sharp_simultaneous_optimization_one_shared_7_4_2
    {a b : Ordinal.{0}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) (hb : 0 < b) (hba : b ≤ a)
    {I : Type v} [Countable I] [Nonempty I]
    {Y : Type w} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (H : Setoid Y) (hA : AnalyticBorelGraph H.r) :
    AllOriginalSystemsHaveOneSharedOptimum
      (actualRawPrefixSetoid M hc a) (actualFSSetoid M.L b) H I ↔
        ¬ Chapter1.Reduces (FS M.L (badCutThreshold a b)).rel H.r := by
  let t := badCutThreshold a b
  have ht : 0 < t := badCutThreshold_pos hb hba
  have hta : t ≤ a := (badCutThreshold_mem (a := a) hb).1
  let P := actualRawPrefixSetoid M hc a
  let L := actualFSSetoid M.L b
  constructor
  · intro hAll hRed
    have down : Chapter1.Reduces (ActualPrefix M t) (FS M.L t).rel := (M.initial t ht hta).2
    obtain ⟨f,mf,hf⟩ := down.trans hRed
    let f₀ : Observation (fun _ : Unit => Y) (fun _ => H) P :=
      ⟨fun _ => f,fun _ => mf,fun _ x y h => (hf x y).mp
        ((actualPrefixChain M).decreasing hta le_rfl h)⟩
    let obs : Observation (fun _ : I => Y) (fun _ => H) P := repeatOneControl H f₀
    let B (_ : I) := actualRawPrefixSetoid M hc t
    have hB (i : I) : MeasurableSet {p : ActualDiagram M × ActualDiagram M | (B i).r p.1 p.2} :=
      prefixBorel M.L hc (printedDiagramSpec M.schedule) t
    have hreflect (i : I) (x y : ActualDiagram M)
        (h : H.r (obs.eval i x) (obs.eval i y)) : (B i).r x y := (hf x y).mpr h
    have hP (i : I) (x y : ActualDiagram M) (h : P.r x y) : (B i).r x y :=
      (actualPrefixChain M).decreasing hta le_rfl h
    let _ : Countable (Rank a) := hc
    let _ : StandardBorelSpace (ActualDiagram M) := diagramStandard (printedDiagramSpec M.schedule)
    obtain ⟨code,mcode,icode⟩ := measurable_injection_nat_bool_of_countablySeparated (ActualDiagram M)
    let E := prefixHaarSystem B hB hP code mcode icode
    have c := prefixHaarSystem_has_analytic_class_controls obs B hB hP hreflect code mcode icode
    have opt := hAll f₀ E c
    have hx := printed_joint_laws_haar_test_necessity (fun _ => ActualDiagram M) B hB P (lawLift L)
      (prefixObservation B hP) (fun _ => code) (fun _ => mcode) (fun _ => icode)
      (fun _ => jointFixedOptimal_lawLift_iff.mpr opt)
    have hj : ∀ _ : I, t ≤ t := fun _ => le_rfl
    have hcut : Chapter1.cut (fun _ : I => t) univ = t := by
      apply le_antisymm (Chapter1.cut_le_height hj univ)
      let i₀ : I := Classical.choice (inferInstance : Nonempty I)
      exact Chapter1.le_cut hj (show i₀ ∈ (univ : Set I) from trivial)
    obtain ⟨r,hr⟩ := hx
    exact no_copy_in_actual_critical_prefix_joint_fibre M hc hb hba (fun _ : I => t)
      hj hcut ⟨lowerLawCopy r, fun i x y => hr i (.up x) (.up y)⟩
  · intro hNo f E hControl
    have hNoProd : ¬ Chapter1.Reduces (FS M.L t).rel (ProductComparator (fun _ : Unit => H.r)) :=
      fun h => hNo (h.trans (single_control_target_projection H))
    have hFibres := actual_threshold_forces_all_joint_fibres M hc hb hba
      (fun _ : Unit => Y) (fun _ => H) (fun _ => hA) hNoProd
    obtain ⟨r,hr⟩ := hFibres f
    let _ : Nonempty (ULift.{1} (FS M.L b).carrier) := ⟨.up (FS M.L b).point⟩
    apply jointFixedOptimal_lawLift_iff.mp
    exact joint_optimum_from_one_actual_control_fibre (repeatOneControl H f)
      (prime_lawLift (actual_positive_FS_prime_to_equality_same_ladder M hc hb hba))
      E hControl (liftLawCopy r) (fun _ x y => hr () x.down y.down)

end

end InvariantsUniversality.Transport.SharpCommonLaw742

#print axioms InvariantsUniversality.Transport.SharpCommonLaw742.threshold_excluded_of_all_original_joint_optima
#print axioms InvariantsUniversality.Transport.SharpCommonLaw742.printed_sharp_simultaneous_optimization_7_4_2
#print axioms InvariantsUniversality.Transport.SharpCommonLaw742.printed_sharp_simultaneous_optimization_one_shared_7_4_2
