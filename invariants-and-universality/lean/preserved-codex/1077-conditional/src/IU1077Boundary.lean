import IU1077Consequences

set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077
noncomputable section
open Function InvariantsUniversality.RankCut

/-- The printed existential, retained as a statement only. -/
def Printed : Prop :=
  ∃ (G : Type) (_ : Group G), Countable G ∧ Group.FG G ∧
    (∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
        [MulAction G X] [MeasurableConstSMul G X],
      ¬ ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (E : Setoid Y),
        BorelRel E → (∀ y, {z | E y z}.Countable) →
        ∃ f : Y → X, Measurable f ∧ (∀ x, {y | f y = x}.Countable) ∧
          ∀ y z, E y z → MulAction.orbitRel G X (f y) (f z)) ∧
    (letI : MeasurableSpace (Subgroup G) := MeasurableSpace.comap
        (fun (H : Subgroup G) (g : G) => decide (g ∈ H)) inferInstance
     ∀ (K : Type) [Group K] [Countable K] (X : Type)
         [MeasurableSpace X] [StandardBorelSpace X] [MulAction K X]
         [MeasurableConstSMul K X] [IsCancelSMul K X],
       ¬ ∃ f : Subgroup G → X, BorelReduction
         (MulAction.orbitRel (ConjAct G) (Subgroup G)) (MulAction.orbitRel K X) f)

/-- The unresolved group construction in the first citation. -/
def MonsterExists : Prop :=
  ∃ (J : Type) (_ : Group J) (p : Nat.Primes), Monster J p ∧
    Nonempty (Cover.Multiplier J ≃* FreeCentre)

/-- The unresolved group construction in the second citation. -/
def KazhdanExists : Prop :=
  ∃ (D : Type) (_ : Group D), Infinite D ∧ IsSimpleGroup D ∧ QuasiFinite D ∧ Kazhdan D

/-- Properties of a fixed restricted wreath product, with both conclusions on
the identical carrier. No existence claim about J or D is made here. -/
theorem properties (J D : Type) [Group J] [Group D]
    [Infinite J] [IsSimpleGroup J] [Group.FG J] [Infinite D] [IsSimpleGroup D]
    (hj : QuasiFinite J) (hd : QuasiFinite D) (hk : Kazhdan D)
    (m : Cover.Multiplier J ≃* FreeCentre) :
    let G := Witness J D
    Countable G ∧ Group.FG G ∧
    (∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
        [MulAction G X] [MeasurableConstSMul G X],
      ¬ ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (E : Setoid Y),
        BorelRel E → (∀ y, {z | E y z}.Countable) →
        ∃ f : Y → X, Measurable f ∧ (∀ x, {y | f y = x}.Countable) ∧
          ∀ y z, E y z → MulAction.orbitRel G X (f y) (f z)) ∧
    (letI : MeasurableSpace (Subgroup G) := MeasurableSpace.comap
        (fun (H : Subgroup G) (g : G) => decide (g ∈ H)) inferInstance
     ∀ (K : Type) [Group K] [Countable K] (X : Type)
         [MeasurableSpace X] [StandardBorelSpace X] [MulAction K X]
         [MeasurableConstSMul K X] [IsCancelSMul K X],
       ¬ ∃ f : Subgroup G → X, BorelReduction
         (MulAction.orbitRel (ConjAct G) (Subgroup G)) (MulAction.orbitRel K X) f) := by
  have := kazhdan_fg hd hk
  have := countable_fg D
  have : Group.IsPerfect J := simple_perfect
  refine ⟨witness_countable,witness_fg,?_,?_⟩
  · intro X mx sx ax cx univ
    obtain ⟨f,hf⟩ := probe_test (J := J) (D := D) univ
    exact no_probe hj hd hk f hf
  · intro K gk ck X mx sx ax cx fx h
    obtain ⟨f,hf⟩ := h
    exact no_free_target (K := K) hd hk (Cover.fromMultiplier (simple_center J) m) f hf

end
end IU1077
