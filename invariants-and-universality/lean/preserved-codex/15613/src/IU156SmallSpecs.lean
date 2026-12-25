module
public import IU156Conjugation

/-! Numerical properties of the groups in Corollary 15.6.3. -/
@[expose] public section
open scoped commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Small

def Three (G : Type u) [Group G] : Prop :=
  (∀ x y z t : G, ⁅⁅⁅x,y⁆,z⁆,t⁆ = 1) ∧ (∃ x y z : G, ⁅⁅x,y⁆,z⁆ ≠ 1)

def Exact (m : ℕ) (G : Type u) [Group G] : Prop :=
  (∀ x : G, x ^ m = 1) ∧ ∃ x : G, orderOf x = m

def Fails (G : Type u) [Group G] : Prop := ∃ q w : G, ⁅⁅q,w⁆,w⁆ ≠ 1

def Roots (G : Type u) [Group G] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ y : G, ∃! x : G, x ^ n = y

def TorsionFree (G : Type u) [Group G] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : G, x ^ n = 1 → x = 1

end IU.Root.Ch17.JointGroups.Boundary.Small
