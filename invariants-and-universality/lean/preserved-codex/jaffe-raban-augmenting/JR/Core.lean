import IUObservableAnalyticOrderStock
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith

/-! The binary cost, the two directed edge types, and indicator certificates. -/
noncomputable section
open Set Relation
open scoped Classical
namespace JR

variable {X Y Z : Type*}

def cost (R : Set (X × Y)) (x : X) (y : Y) : ℝ := if (x,y) ∈ R then 0 else 1

def Cyclic (R M : Set (X × Y)) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X) (y : Fin n → Y), (∀ i, (x i, y i) ∈ M) →
    ∀ σ : Equiv.Perm (Fin n), ∑ i, cost R (x i) (y i) ≤ ∑ i, cost R (x i) (y (σ i))

/-- Use the two inclusions in the bipartite case, and the two identity maps
for the one-space case. -/
def Edge (R M : Set (X × Y)) (p : X → Z) (q : Y → Z) (u v : Z) : Prop :=
  (∃ x y, (x,y) ∈ R ∧ p x = u ∧ q y = v) ∨
  (∃ x y, (x,y) ∈ M ∩ R ∧ q y = u ∧ p x = v)

def NoPath (R M : Set (X × Y)) (p : X → Z) (q : Y → Z) : Prop :=
  ∀ a b e d, (a,b) ∈ M \ R → (e,d) ∈ M \ R →
    ¬ ReflTransGen (Edge R M p q) (p a) (q d)

abbrev Bipartite (R M : Set (X × Y)) : Prop :=
  NoPath R M (Sum.inl : X → X ⊕ Y) Sum.inr

def bit (A : Set X) : X → ℝ := A.indicator (fun _ => 1)

theorem bit_measurable [MeasurableSpace X] {A : Set X} (hA : MeasurableSet A) :
    Measurable (bit A) := measurable_const.indicator hA

def Tight (R M : Set (X × Y)) (A : Set X) (B : Set Y) : Prop :=
  (∀ x y, bit A x - bit B y ≤ cost R x y) ∧
  (∀ x y, (x,y) ∈ M → bit A x - bit B y = cost R x y)

def Indicators [MeasurableSpace X] [MeasurableSpace Y] (R M : Set (X × Y)) : Prop :=
  ∃ A : Set X, ∃ B : Set Y, MeasurableSet A ∧ MeasurableSet B ∧ Tight R M A B

def Single [MeasurableSpace X] (R M : Set (X × X)) : Prop :=
  ∃ A : Set X, MeasurableSet A ∧ Tight R M A A

theorem tight_cyclic {R M : Set (X × Y)} {A : Set X} {B : Set Y}
    (h : Tight R M A B) : Cyclic R M := by
  intro n x y hm σ
  calc
    _ = ∑ i, (bit A (x i) - bit B (y i)) :=
      Finset.sum_congr rfl fun i _ => (h.2 _ _ (hm i)).symm
    _ = ∑ i, (bit A (x i) - bit B (y (σ i))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Equiv.sum_comp σ (fun i => bit B (y i))]
    _ ≤ _ := Finset.sum_le_sum fun i _ => h.1 _ _

theorem indicators_cyclic [MeasurableSpace X] [MeasurableSpace Y]
    {R M : Set (X × Y)} (h : Indicators R M) : Cyclic R M := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact tight_cyclic h

theorem single_cyclic [MeasurableSpace X] {R M : Set (X × X)}
    (h : Single R M) : Cyclic R M := by
  obtain ⟨_, _, h⟩ := h
  exact tight_cyclic h

end JR
