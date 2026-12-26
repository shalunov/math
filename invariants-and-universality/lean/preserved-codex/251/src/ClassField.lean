import ParameterTest

/-! Least-Supports 1207–1210. Verify all of the field hypotheses for this
specific class assignment. The common point remains a separate result. -/

open Set Function MeasureTheory

namespace LS.IdealPrime

universe v u

variable {J : Type} {Y : Type u} {F : Setoid Y}

def relation (F : Setoid Y) (h : X J → Y) : Set (X J × Y) :=
  {p | F.r (h p.1) p.2}

def ideals (I : Assignment F) (h : X J → Y) (x : X J) : SmallIdeal Y :=
  I.ambient (h x)

theorem ideals_small (I : Assignment F) (h : X J → Y) (x : X J) (a : Set Y) :
    (ideals I h x).small a ↔
      (I.relative (h x)).small {z : cls F (h x) | z.val ∈ a} := Iff.rfl

/-- The data required at the input of ls:idealfield. The parameter universe
is arbitrary. The field carries no common-point conclusion. -/
structure FieldInput [MeasurableSpace Y] [TopologicalSpace Y]
    (K : X J → SmallIdeal Y) (R : Set (X J × Y)) : Prop where
  invariant : ∀ x x', P x x' → K x = K x'
  ccc : ∀ x, CCC (K x)
  tests : ∀ (D : Type v) [MeasurableSpace D] [StandardBorelSpace D]
    (A : Set (X J × D × Y)), MeasurableSet A →
      MeasurableSet {z : X J × D | ¬ (K z.1).small {y | (z.1,z.2,y) ∈ A}}
  analytic : AnalyticSet R
  positive : ∀ x, ¬ (K x).small {y | (x,y) ∈ R}

variable [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [BorelSpace Y] in
theorem relation_analytic [Countable J] (I : Idealistic F) {h : X J → Y}
    (hc : Continuous h) : AnalyticSet (relation F h) := by
  let : MetricSpace (X J) := TopologicalSpace.metrizableSpaceMetric _
  have : PolishSpace (X J) := by infer_instance
  have ht : Continuous (fun p : X J × Y => (h p.1,p.2)) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  exact I.analytic.preimage ht

/-- Specialize the field to the actual continuous injection h and its F-classes. -/
theorem class_field [Countable J] [Nonempty J] (I : Idealistic F) {h : X J → Y}
    (hc : Continuous h) (hi : Injective h) (hh : Hom F h) :
    FieldInput.{v,u} (ideals I.toAssignment h) (relation F h) where
  invariant x x' hp := I.toAssignment.congr (hh x x' hp)
  ccc x := lift_ccc (I.chain (h x)).ccc
  tests _ _ _ _ hA := parameter_positive I.test hc hi hh hA
  analytic := relation_analytic I hc
  positive x := I.toAssignment.whole_positive (h x)

end LS.IdealPrime
