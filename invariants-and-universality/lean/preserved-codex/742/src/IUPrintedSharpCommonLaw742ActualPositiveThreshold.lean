import IUPrintedSharpCommonLaw742SameLadderCriticalProductCut

open Set Function Ordinal MeasureTheory Topology
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.SharpCommonLaw742

noncomputable section

universe u v w

/-- The printed prime-to-equality input on J_b, keeping precisely the
top diagram's ladder. Smoothness rules out every positive canonical
cut, and all-prefix preservation gives a full J_b copy. -/
theorem actual_positive_FS_prime_to_equality_same_ladder {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a))
    (hb : 0 < b) (hba : b ≤ a) :
    PrimeToEquality (actualFSSetoid M.L b) := by
  intro c mc hcE
  let D := ActualDiagram M
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace D := diagramPolish (printedDiagramSpec M.schedule)
  let _ : BorelSpace D := actualDiagramBorel hc M
  obtain ⟨up,mup,hup⟩ := (M.initial b hb hba).1
  obtain ⟨down,mdown,hdown⟩ := (M.initial b hb hba).2
  let cD : D → FairTape := c ∘ down
  have mC : Measurable cD := mc.comp mdown
  let K (_ : Unit) (x y : D) := cD x = cD y
  have hK : Chapter1.AnalyticCoarsenings (ActualPrefix M a) K := by
    refine ⟨?_,?_,?_⟩
    · intro _
      exact (measurableSet_eq_fun (mC.comp measurable_fst) (mC.comp measurable_snd)).analyticSet
    · intro _
      exact ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
    · intro _ x y hxy
      exact hcE _ _ ((hdown x y).mp ((actualPrefixChain M).decreasing hba le_rfl hxy))
  obtain ⟨g,j,mg,hj,hP,hRead⟩ := actual_all_prefixes_analytic_canonization
    M hc (hb.trans_le hba) K hK
  have hzero : j () = 0 := by
    by_contra hn
    have hpos : 0 < j () := bot_lt_iff_ne_bot.mpr hn
    have hborelEq : Chapter1.Reduces (ActualPrefix M (j ())) (@Eq FairTape) :=
      ⟨cD ∘ g, mC.comp mg, fun x y => (hRead () x y).symm⟩
    have hclear : Chapter1.Reduces (@Eq FairTape) (FS M.L 0).rel := by
      rw [fs_zero]
      exact ⟨id,measurable_id,fun _ _ => Iff.rfl⟩
    exact (Chapter4.VirtualBaire.fs_strict_of_lt M.L (countableOrdinalDown hc (hj ())) hpos)
      ((Chapter1.Reduces.trans (M.initial (j ()) hpos (hj ())).1 hborelEq).trans hclear)
  let e : (FS M.L b).carrier → (FS M.L b).carrier := down ∘ g ∘ up
  refine ⟨⟨e, mdown.comp (mg.comp mup), ?_⟩, ?_⟩
  · intro x y
    exact (hdown (g (up x)) (g (up y))).symm.trans
      ((hP b hba (up x) (up y)).trans ((hup x y).symm))
  · intro x y
    change K () (g (up x)) (g (up y))
    apply (hRead () (up x) (up y)).2
    rw [hzero]
    exact (actualPrefixChain M).zero _ _

/-- The analytic graph of the actual countable product of comparisons;
this is not an assumption that any target comparison is Borel. -/
theorem actual_analytic_productComparator {I : Type v} [Countable I] [Nonempty I]
    {Y : I → Type w} [∀ i, MeasurableSpace (Y i)] [∀ i, StandardBorelSpace (Y i)]
    (R : ∀ i, Chapter1.Relation (Y i)) (hR : ∀ i, AnalyticBorelGraph (R i)) :
    AnalyticBorelGraph (ProductComparator R) := by
  unfold AnalyticBorelGraph
  let := upgradeStandardBorel (∀ i, Y i)
  have he : {z : (∀ i, Y i) × (∀ i, Y i) | ProductComparator R z.1 z.2} =
      ⋂ i, {z : (∀ i, Y i) × (∀ i, Y i) | R i (z.1 i) (z.2 i)} := by
    ext z
    simp only [ProductComparator, Set.mem_ofPred, Set.mem_iInter]
  rw [he]
  apply AnalyticSet.iInter
  intro i
  have hi := hR i
  unfold AnalyticBorelGraph at hi
  let := upgradeStandardBorel (Y i)
  have hf : Measurable (fun z : (∀ i, Y i) × (∀ i, Y i) => (z.1 i,z.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact Chapter1.analytic_preimage_measurable hi hf

/-- The negative product reduction bound forces a common actual
fiber, by the original §4.3.1 theorem and the original top diagram
transport. -/
theorem actual_threshold_forces_all_joint_fibres {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a))
    (hb : 0 < b) (hba : b ≤ a)
    {I : Type v} [Countable I] [Nonempty I]
    (Y : I → Type w) [∀ i, MeasurableSpace (Y i)] [∀ i, StandardBorelSpace (Y i)]
    [∀ i, Nonempty (Y i)] (H : ∀ i, Setoid (Y i)) (hA : ∀ i, AnalyticBorelGraph (H i).r)
    (hNo : ¬ Chapter1.Reduces (FS M.L (badCutThreshold a b)).rel
      (ProductComparator (fun i => (H i).r))) :
    JointFiberCarries Y H (actualRawPrefixSetoid M hc a) (actualFSSetoid M.L b) := by
  intro f
  let R := ProductComparator (fun i => (H i).r)
  have hR : Equivalence R :=
    ⟨fun x i => (H i).refl _, fun h i => (H i).symm (h i),
      fun h h' i => (H i).trans (h i) (h' i)⟩
  have hAna : AnalyticBorelGraph R := actual_analytic_productComparator (fun i => (H i).r) hA
  have hTests : PrintedAllTargetAndFiberTests.{u,max v w,0} M R :=
    printed_all_target_and_fiber_tests_4_3_1 M R hc (hb.trans_le hba) hR hAna
  have hForce : AllHomomorphismsForce (FS M.L a).rel R (FS M.L b).rel :=
    (hTests.2.2.2 b hb hba).2 hNo
  obtain ⟨u,mu,hu⟩ := fs_to_actual_prefix (hb.trans_le hba) M
  let F (x : (FS M.L a).carrier) (i : I) := f.eval i (u x)
  have hF : Homomorphism (FS M.L a).rel R F :=
    ⟨measurable_pi_iff.2 (fun i => (f.b i).comp mu),
      fun x y h i => f.respects i (u x) (u y) ((hu x y).mp h)⟩
  obtain ⟨x₀,g,mg,hg⟩ := hForce F hF
  let g' (z : (FS M.L b).carrier) : ActualDiagram M := u (g z).val
  refine ⟨⟨g',mu.comp (measurable_subtype_coe.comp mg), ?_⟩, ?_⟩
  · intro x y
    exact (hu (g x).val (g y).val).symm.trans (hg x y).symm
  · intro i x y
    exact (H i).trans ((H i).symm ((g x).property i)) ((g y).property i)

/- A diagram for Ordinal.{0} lies in Type 1, whereas each FS carrier
lies in Type. The public §7.4.1 producer takes both in the same universe.
Use the measurable ULift equivalence only inside its applications. -/
section ChangeUniverse

variable {A : Type 1} {Z : Type} [MeasurableSpace A] [MeasurableSpace Z]
variable {P : Setoid A} {L : Setoid Z}

abbrev lawLift (L : Setoid Z) : Setoid (ULift.{1} Z) :=
  Setoid.comap ULift.down L

def liftLawCopy (r : BorelRelCopy L P) : BorelRelCopy (lawLift L) P :=
  ⟨r.run ∘ ULift.down, r.b.comp measurable_down, fun _ _ => r.rel _ _⟩

def lowerLawCopy (r : BorelRelCopy (lawLift L) P) : BorelRelCopy L P :=
  ⟨r.run ∘ ULift.up, r.b.comp measurable_up, fun x y => r.rel (.up x) (.up y)⟩

theorem prime_lawLift (h : PrimeToEquality L) : PrimeToEquality (lawLift L) := by
  intro c mc hc
  obtain ⟨r,hr⟩ := h (c ∘ ULift.up) (mc.comp measurable_up)
    (fun x y e => hc (.up x) (.up y) e)
  exact ⟨⟨ULift.up ∘ r.run ∘ ULift.down, measurable_up.comp (r.b.comp measurable_down),
    fun x y => r.rel x.down y.down⟩, fun x y => hr x.down y.down⟩

theorem jointFixedOptimal_lawLift_iff {I : Type*} {W : I → Type}
    [∀ i, MeasurableSpace (W i)] {Q : ∀ i, Set (Measure (W i))}
    {S : ∀ i, Set (A × W i)} :
    JointFixedOptimal P (lawLift L) W Q S ↔ JointFixedOptimal P L W Q S := by
  constructor
  · rintro ⟨r,p,hq,h⟩
    exact ⟨lowerLawCopy r,p,hq,fun i z => h i (.up z)⟩
  · rintro ⟨r,p,hq,h⟩
    exact ⟨liftLawCopy r,p,hq,fun i z => h i z.down⟩

end ChangeUniverse

/-- Positive direction of §7.4.2, for the actual source diagram and
all original heterogeneous experiments. The countable ordinals are
represented in the ordinary universe of the printed experiment types. -/
theorem all_original_joint_optima_of_actual_threshold_exclusion {a b : Ordinal.{0}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a))
    (hb : 0 < b) (hba : b ≤ a)
    {I : Type v} [Countable I] [Nonempty I]
    (Y : I → Type w) [∀ i, MeasurableSpace (Y i)] [∀ i, StandardBorelSpace (Y i)]
    [∀ i, Nonempty (Y i)] (H : ∀ i, Setoid (Y i)) (hA : ∀ i, AnalyticBorelGraph (H i).r)
    (hNo : ¬ Chapter1.Reduces (FS M.L (badCutThreshold a b)).rel
      (ProductComparator (fun i => (H i).r))) :
    AllOriginalSystemsHaveJointOptimum Y H
      (actualRawPrefixSetoid M hc a) (actualFSSetoid M.L b) := by
  intro f E hControl
  apply jointFixedOptimal_lawLift_iff.mp
  refine printed_7_4_1_joint_optimal_laws Y H
    (prime_lawLift (actual_positive_FS_prime_to_equality_same_ladder M hc hb hba))
    ?_ f E hControl
  intro g
  obtain ⟨r,hr⟩ := actual_threshold_forces_all_joint_fibres M hc hb hba Y H hA hNo g
  exact ⟨liftLawCopy r, fun i x y => hr i x.down y.down⟩

end

end InvariantsUniversality.Transport.SharpCommonLaw742

#print axioms InvariantsUniversality.Transport.SharpCommonLaw742.actual_positive_FS_prime_to_equality_same_ladder
#print axioms InvariantsUniversality.Transport.SharpCommonLaw742.actual_analytic_productComparator
#print axioms InvariantsUniversality.Transport.SharpCommonLaw742.actual_threshold_forces_all_joint_fibres
#print axioms InvariantsUniversality.Transport.SharpCommonLaw742.all_original_joint_optima_of_actual_threshold_exclusion
