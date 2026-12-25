module
public import IU156SmallLower
public import IU156SplitCore

/-! Corollary 15.6.3. The witnesses are split groups in powers of
the seed and contain a copy of the seed. This makes the class and
the exponent exact. -/
@[expose] public section
open scoped commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Small

def InPower (Seed : Type u) [Group Seed] (G : Type u) [Group G] : Prop :=
  ∃ (X : Type u) (m : G →* (X → Seed)), Function.Injective m

def Splits (G : Type u) [Group G] : Prop :=
  ∃ (T U : Type u) (_ : AddCommGroup T) (_ : AddCommGroup U)
    (ψ : Multiplicative U →* MulAut (Multiplicative T)),
    Nonempty (G ≃* SemidirectProduct (Multiplicative T) (Multiplicative U) ψ)

def SplitsTwo (G : Type u) [Group G] : Prop :=
  ∃ (T U : Type u) (_ : AddCommGroup T) (_ : AddCommGroup U)
    (ψ : Multiplicative U →* MulAut (Multiplicative T)),
    (∀ x : T, x+x = 0) ∧ (∀ x : U, x+x = 0) ∧
    Nonempty (G ≃* SemidirectProduct (Multiplicative T) (Multiplicative U) ψ)

variable {S A : Type u} [Group S] [Group A]

theorem three_of_power (h : Three S) (hA : InPower S A)
    (hi : ∃ g : S →* A, Function.Injective g) : Three A := by
  obtain ⟨X,e,he⟩ := hA
  obtain ⟨g,hg⟩ := hi
  constructor
  · intro x y z t
    apply he
    simp only [map_commutatorElement,map_one]
    funext i
    exact h.1 (e x i) (e y i) (e z i) (e t i)
  · obtain ⟨x,y,z,hne⟩ := h.2
    refine ⟨g x,g y,g z,?_⟩
    rw [← map_commutatorElement,← map_commutatorElement,← g.map_one]
    exact fun h => hne (hg h)

theorem exact_of_power {m : ℕ} (h : Exact m S) (hA : InPower S A)
    (hi : ∃ g : S →* A, Function.Injective g) : Exact m A := by
  obtain ⟨X,e,he⟩ := hA
  obtain ⟨g,hg⟩ := hi
  constructor
  · intro x
    apply he
    rw [map_pow,map_one]
    funext i
    exact h.1 (e x i)
  · obtain ⟨x,hx⟩ := h.2
    exact ⟨g x,(orderOf_injective g hg x).trans hx⟩

#print axioms three_of_power
#print axioms exact_of_power
end IU.Root.Ch17.JointGroups.Boundary.Small
