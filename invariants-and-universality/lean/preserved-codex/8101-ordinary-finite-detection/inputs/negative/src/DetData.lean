import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable

/-! §8.10.1. Quotient events and their finite joint prefix cylinders.
Only pullbacks are given Borel and category tests. -/

namespace IU8101
open Set

universe u
variable {Y : Type u} [MeasurableSpace Y]

/-- Countable Borel equivalence relations, with their actual quotient setoid. -/
structure CBER (Y : Type u) [MeasurableSpace Y] where
  rel : Setoid Y
  graph : MeasurableSet {z : Y × Y | rel.r z.1 z.2}
  classes : ∀ x, Set.Countable {y | rel.r x y}

def Invariant (F : CBER Y) (A : Set Y) : Prop :=
  ∀ ⦃x y⦄, F.rel.r x y → (x ∈ A ↔ y ∈ A)

def Ergodic [TopologicalSpace Y] (F : CBER Y) : Prop :=
  ∀ A : Set Y, MeasurableSet A → Invariant F A → IsMeagre A ∨ IsMeagre Aᶜ

variable {X : ℕ → Type u} [∀ i, MeasurableSpace (X i)] (E : ∀ i, CBER (X i))

abbrev Target := ∀ i, Quotient (E i).rel
abbrev Head (n : ℕ) := ∀ i : Fin n, Quotient (E i.val).rel

def q (x : ∀ i, X i) : Target E := fun i => Quotient.mk (E i).rel (x i)

def qHead (n : ℕ) (x : ∀ i : Fin n, X i.val) : Head E n :=
  fun i => Quotient.mk (E i.val).rel (x i)

def takeHead (n : ℕ) (y : Target E) : Head E n := fun i => y i.val

variable [∀ i, TopologicalSpace (X i)]

def exceptions : Set ℕ := {i | ¬Ergodic (E i)}

def Cylinder (C : Set (Target E)) : Prop :=
  ∃ (n : ℕ) (D : Set (Head E n)), MeasurableSet (qHead E n ⁻¹' D) ∧
    IsMeagre (qHead E n ⁻¹' D) ∧ C = takeHead E n ⁻¹' D

def Covered (A : Set (Target E)) : Prop :=
  ∃ c : Set (Set (Target E)), c.Countable ∧ (∀ C ∈ c, Cylinder E C) ∧ A ⊆ ⋃₀ c

/-- Index the selected coordinates by the subtype of all exceptions.
The unrestricted coordinates of the smaller product are the full spaces. -/
structure Tests where
  A : ∀ i, Set (X i)
  U : ∀ i, Set (X i)
  V : ∀ i, Set (X i)
  borel : ∀ i, MeasurableSet (A i)
  invariant : ∀ i, Invariant (E i) (A i)
  openU : ∀ i, IsOpen (U i)
  nonemptyU : ∀ i, (U i).Nonempty
  openV : ∀ i, IsOpen (V i)
  nonemptyV : ∀ i, (V i).Nonempty
  good : ∀ i, IsMeagre ((A i)ᶜ ∩ U i)
  bad : ∀ i ∈ exceptions E, IsMeagre (A i ∩ V i)
  unrestricted : ∀ i ∉ exceptions E, A i = univ ∧ U i = univ

namespace Tests
variable {E} (T : Tests E)

def hit : Set (∀ i, X i) := {x | ∀ i ∈ exceptions E, x i ∈ T.A i}

def event : Set (Target E) := q E '' T.hit

/-- All coordinates may move at once. -/
theorem saturated {x y : ∀ i, X i} (h : ∀ i, (E i).rel.r (x i) (y i)) :
    x ∈ T.hit ↔ y ∈ T.hit :=
  ⟨fun hx i hi => (T.invariant i (h i)).mp (hx i hi),
   fun hy i hi => (T.invariant i (h i)).mpr (hy i hi)⟩

theorem pullback : q E ⁻¹' T.event = T.hit := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    exact (T.saturated (x := y) (y := x) fun i => Quotient.exact (congrFun he i)).mp hy
  · exact fun hx => ⟨x, hx, rfl⟩

theorem hit_borel : MeasurableSet T.hit := by
  have he : T.hit = ⋂ i : exceptions E, Function.eval i.val ⁻¹' T.A i.val := by
    ext x
    exact ⟨fun hx => mem_iInter.mpr fun i => hx _ i.property,
      fun hx i hi => mem_iInter.mp hx ⟨i,hi⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun i => (T.borel i.val).preimage (measurable_pi_apply i.val)

#print axioms saturated
#print axioms pullback
#print axioms hit_borel

end Tests
end IU8101
