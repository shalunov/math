import Mathlib.MeasureTheory.Constructions.Polish.Basic

open Set Function MeasureTheory
open scoped Classical

namespace InvariantsUniversality.HomogeneousHost
namespace Scott

universe u
variable {X : Type u} [MeasurableSpace X]

abbrev Word := List ℕ
abbrev Node := List (ℕ × ℕ)

/-- A countable relational structure on the natural numbers. At each finite
    tuple the bits give the entries for relation symbols of that arity. -/
abbrev Diagram := Word → ℕ → Bool

def Isomorphic (M N : Diagram) : Prop :=
  ∃ e : ℕ ≃ ℕ, ∀ t, M t = N (t.map e)

/-- Borel classification in a countable language with countable universe.
    Symbols are indexed separately at each arity. -/
def Classifiable (E : Setoid X) : Prop :=
  ∃ M : X → Diagram, Measurable M ∧ ∀ x y, E.r x y ↔ Isomorphic (M x) (M y)

theorem allB {Y : Type*} [MeasurableSpace Y] {I : Type*} [Countable I]
    {P : Y → I → Prop} (h : ∀ i, MeasurableSet {y | P y i}) :
    MeasurableSet {y | ∀ i, P y i} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter h

theorem exB {Y : Type*} [MeasurableSpace Y] {I : Type*} [Countable I]
    {P : Y → I → Prop} (h : ∀ i, MeasurableSet {y | P y i}) :
    MeasurableSet {y | ∃ i, P y i} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion h

theorem iffB {Y : Type*} [MeasurableSpace Y] {P Q : Y → Prop}
    (h : MeasurableSet {y | P y}) (k : MeasurableSet {y | Q y}) :
    MeasurableSet {y | P y ↔ Q y} := by
  have e : {y | P y ↔ Q y} = ({y | P y} ∩ {y | Q y}) ∪ ({y | P y}ᶜ ∩ {y | Q y}ᶜ) := by
    ext y
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  rw [e]
  exact (h.inter k).union (h.compl.inter k.compl)

theorem constB {Y : Type*} [MeasurableSpace Y] (a : Prop) : MeasurableSet {_y : Y | a} := by
  by_cases h : a <;> simp [h]

abbrev Probe := ℕ ⊕ (ℕ × ℕ) ⊕ (Word × ℕ)

def atNum (u : Word) (i : ℕ) := u[i]?.getD 0

/-- Include equality and arbitrary substitutions, allowing repeated positions. -/
def test (M : Diagram) (u : Word) : Probe → Prop
  | .inl n => u.length = n
  | .inr (.inl (i,j)) => u[i]? = u[j]?
  | .inr (.inr (w,n)) => (∀ i ∈ w, i < u.length) ∧ M (w.map (atNum u)) n = true

def Atomic (M : Diagram) (u : Word) (N : Diagram) (v : Word) : Prop :=
  ∀ z, test M u z ↔ test N v z

theorem test_borel {M : X → Diagram} (m : Measurable M) (u : Word) (z : Probe) :
    MeasurableSet {x | test (M x) u z} := by
  rcases z with n | (⟨i,j⟩ | ⟨w,n⟩)
  · exact constB (Y:=X) _
  · exact constB (Y:=X) _
  · exact (constB (Y:=X) (∀ i ∈ w, i < u.length)).inter
      (((measurable_pi_apply n).comp ((measurable_pi_apply (w.map (atNum u))).comp m))
        (measurableSet_singleton true))

theorem atomic_borel {M N : X → Diagram} (m : Measurable M) (n : Measurable N)
    (u v : Word) : MeasurableSet {x | Atomic (M x) u (N x) v} :=
  allB fun z => iffB (test_borel m u z) (test_borel n v z)

theorem atomic_iso {M N : Diagram} (e : ℕ ≃ ℕ) (h : ∀ t, M t = N (t.map e))
    (u : Word) : Atomic M u N (u.map e) := by
  rintro (n | (⟨i,j⟩ | ⟨w,n⟩))
  · simp [test]
  · simp only [test, List.getElem?_map]
    exact ⟨congrArg (Option.map e), fun h => Option.map_injective e.injective h⟩
  · simp only [test, List.length_map]
    apply and_congr_right
    intro valid
    rw [h, List.map_map]
    have same : w.map (e ∘ atNum u) = w.map (atNum (u.map e)) := by
      apply List.map_congr_left
      intro i hi
      simp [atNum, List.getElem?_eq_getElem (valid i hi), List.getElem?_map]
    rw [same]

end Scott
end InvariantsUniversality.HomogeneousHost
