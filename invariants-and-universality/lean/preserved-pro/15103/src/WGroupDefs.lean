import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Arithmetic

open scoped commutatorElement
universe u
namespace Width
variable (G : Type u) [Group G] (I : Type u)

def OneGroup : Prop :=
  ∃ (Q : Type u) (_inst : Group Q) (π : G →* Q), Function.Surjective π ∧
    (∀ a b c : Q, ⁅⁅a,b⁆,c⁆ = 1) ∧
    (∀ x y : G, π x = 1 → ⁅x,y⁆ = 1) ∧
    ∃ s : I → Q, Subgroup.closure (Set.range s) = ⊤

def GroupDiag : Prop :=
  ∃ (a b : I → G) (w t : G), (∀ i, ⁅a i,b i⁆ = w) ∧
    (∀ i j, i ≠ j → ⁅a i,b j⁆ = 1) ∧ ⁅w,t⁆ ≠ 1

def ThirdOrder (p : ℕ) : Prop :=
  ∃ z : G, orderOf z = p ∧ (∀ x y t : G, ∃ n : ℕ, ⁅⁅x,y⁆,t⁆ = z ^ n)

end Width
