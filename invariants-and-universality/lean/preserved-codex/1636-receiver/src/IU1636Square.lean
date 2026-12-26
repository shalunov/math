import IU1635Iteration

namespace IU.Model1636
open EastonGround IU1632

def ColorSquare (P K A : Type) [Preorder P] : Prop :=
  ∃ F : K → K → Index (PosetRO P) A, ∀ t : K → K → Index (PosetRO P) A,
    ∃ f g : K → Index (PosetRO P) K,
      ∀ x y i j a, (f x).piece i ⊓ (g y).piece j ⊓ (t x y).piece a ≤ (F i j).piece a

def BitSquare (P K : Type) [Preorder P] : Prop :=
  ∃ H : K → K → PosetRO P, ∀ t : K → K → PosetRO P,
    ∃ f g : K → Index (PosetRO P) K,
      ∀ x y i j, (f x).piece i ⊓ (g y).piece j ⊓ H i j =
        (f x).piece i ⊓ (g y).piece j ⊓ t x y

end IU.Model1636
