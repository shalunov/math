import Nets

namespace IU17101

abbrev CMG := {G : MG // CompactSpace G}

/-- An exact contraction with at most ε additive loss. -/
def Contracts (ε : ℝ) (H G : MG) : Prop :=
  ∃ f : G →* H, ∀ x y, dist (f x) (f y) ≤ dist x y ∧ dist x y ≤ dist (f x) (f y) + ε

def FiniteMenus (C : Set MG) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : Finset CMG, ∀ G ∈ C, ∃ Q ∈ T, Contracts ε Q.val G

end IU17101
