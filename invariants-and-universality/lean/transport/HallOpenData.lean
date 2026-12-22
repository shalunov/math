module

public import HallOpen

/-! The weighted Hall certificate depends only on the input data tuple. -/

public section

open scoped BigOperators Classical
open Set MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

variable {X Y T : Type*} {W : ℕ}
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]

/-- An actual compact weighted Hall problem. The score is uniquely
determined by the level tuple, as shown below. -/
@[ext] structure WeightedHallData (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] (W : ℕ) where
  left : Measure X
  right : Measure Y
  score : X × Y → ℕ
  level : Fin W → Set (X × Y)
  leftProb : IsProbabilityMeasure left
  rightProb : IsProbabilityMeasure right
  scoreBound : ∀ z, score z ≤ W
  closedLevel : ∀ j, IsClosed (level j)
  memLevel : ∀ j z, z ∈ level j ↔ (j : ℕ) < score z

/-- The selected certificate is intrinsic to the two marginals and the
compact levels; no choice of enumeration or separate score is extra data. -/
theorem weightedHallData_eq_of_marginals_levels {d e : WeightedHallData X Y W}
    (hl : d.left = e.left) (hr : d.right = e.right) (hk : d.level = e.level) : d = e := by
  have hle (a b : WeightedHallData X Y W) (h : a.level = b.level) (z : X × Y) :
      a.score z ≤ b.score z := by
    by_contra nle
    have hlt : b.score z < a.score z := Nat.lt_of_not_ge nle
    let j : Fin W := ⟨b.score z, hlt.trans_le (a.scoreBound z)⟩
    have hm : z ∈ a.level j := (a.memLevel j z).2 hlt
    rw [h] at hm
    exact Nat.lt_irrefl _ ((b.memLevel j z).1 hm)
  have hs : d.score = e.score := funext fun z =>
    le_antisymm (hle d e hk z) (hle e d hk.symm z)
  exact WeightedHallData.ext hl hr hs hk

/-- Observable generators for the usual marginal evaluations and upper
compact tests on the intrinsic datum space. -/
inductive WeightedHallDataTest : Set (WeightedHallData X Y W) → Prop
  | left (U : Set X) (hU : MeasurableSet U) (V : Set ℝ) (hV : MeasurableSet V) :
      WeightedHallDataTest {d | d.left.real U ∈ V}
  | right (U : Set Y) (hU : MeasurableSet U) (V : Set ℝ) (hV : MeasurableSet V) :
      WeightedHallDataTest {d | d.right.real U ∈ V}
  | upper (j : Fin W) (U : Set (X × Y)) (hU : IsOpen U) :
      WeightedHallDataTest {d | d.level j ⊆ U}

instance weightedHallDataMeasurableSpace : MeasurableSpace (WeightedHallData X Y W) :=
  MeasurableSpace.generateFrom {E | WeightedHallDataTest E}

theorem measurable_left_weightedHallEval (U : Set X) (hU : MeasurableSet U) :
    Measurable (fun d : WeightedHallData X Y W => d.left.real U) :=
  fun V hV => MeasurableSpace.measurableSet_generateFrom (WeightedHallDataTest.left U hU V hV)

theorem measurable_right_weightedHallEval (U : Set Y) (hU : MeasurableSet U) :
    Measurable (fun d : WeightedHallData X Y W => d.right.real U) :=
  fun V hV => MeasurableSpace.measurableSet_generateFrom (WeightedHallDataTest.right U hU V hV)

theorem measurable_upper_weightedHallLevel (j : Fin W) (U : Set (X × Y)) (hU : IsOpen U) :
    MeasurableSet {d : WeightedHallData X Y W | d.level j ⊆ U} :=
  MeasurableSpace.measurableSet_generateFrom (WeightedHallDataTest.upper j U hU)

/-- Any presentation with Borel budgets and compact upper-level tests
induces a measurable map to the actual mathematical datum. -/
theorem measurable_weightedHallData_of_tests [MeasurableSpace T]
    (p : T → WeightedHallData X Y W)
    (hleft : ∀ U : Set X, MeasurableSet U → Measurable (fun t => (p t).left.real U))
    (hright : ∀ U : Set Y, MeasurableSet U → Measurable (fun t => (p t).right.real U))
    (hupper : ∀ j U, IsOpen U → MeasurableSet {t | (p t).level j ⊆ U}) :
    Measurable p := by
  apply measurable_generateFrom
  intro E hE
  change WeightedHallDataTest E at hE
  cases hE with
  | left U hU V hV => exact hleft U hU hV
  | right U hU V hV => exact hright U hU hV
  | upper j U hU => exact hupper j U hU

variable [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y] [BorelSpace X] [BorelSpace Y]

/-- One selection on intrinsic datum tuples implements the Borel
certificate uniformly. Pulling it back along two presentations agreeing
in both marginals and all compact levels gives equal prices everywhere. -/
theorem exists_data_only_weightedHall_certificate :
    ∃ (v : WeightedHallData X Y W → ℝ)
      (f : WeightedHallData X Y W × X → ℕ) (g : WeightedHallData X Y W × Y → ℕ),
      Measurable v ∧ Measurable f ∧ Measurable g ∧
      (∀ d x, f (d,x) ≤ W) ∧ (∀ d y, g (d,y) ≤ W) ∧
      (∀ d x y, d.score (x,y) ≤ f (d,x) + g (d,y)) ∧
      (∀ d, (∫ x, (f (d,x) : ℝ) ∂d.left) + (∫ y, (g (d,y) : ℝ) ∂d.right) = v d) ∧
      ∀ d,
        (∃ γ : Measure (X × Y), γ.map Prod.fst = d.left ∧ γ.map Prod.snd = d.right ∧
          (∫ z, (d.score z : ℝ) ∂γ) = v d ∧
          ∀ σ : Measure (X × Y), σ.map Prod.fst = d.left → σ.map Prod.snd = d.right →
            (∫ z, (d.score z : ℝ) ∂σ) ≤ v d) ∧
        IsGLB {c : ℝ | ∃ A : Fin W → Set X, (∀ i, IsOpen (A i)) ∧ Antitone A ∧
          hallChainCost d.left d.right d.level A = c} (v d) ∧
        ∀ (u : X → ℝ) (z : Y → ℝ), Integrable u d.left → Integrable z d.right →
          (∀ x y, (d.score (x,y) : ℝ) ≤ u x + z y) →
          v d ≤ (∫ x, u x ∂d.left) + (∫ y, z y ∂d.right) :=
  exists_borel_weighted_hall_cuts WeightedHallData.left WeightedHallData.right
    WeightedHallData.leftProb WeightedHallData.rightProb measurable_left_weightedHallEval
    measurable_right_weightedHallEval W WeightedHallData.score WeightedHallData.scoreBound
    WeightedHallData.level WeightedHallData.closedLevel measurable_upper_weightedHallLevel
    WeightedHallData.memLevel

end InvariantsUniversality.Transport.FiniteObservable

