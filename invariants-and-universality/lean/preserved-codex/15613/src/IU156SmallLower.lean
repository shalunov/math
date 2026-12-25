module
public import IU156SmallSpecs

/-! The covering assertion of Corollary 15.6.3, printed p. 302. -/
@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Small

def Lower (c d : Cardinal.{u}) (P : ∀ G : Type u, [Group G] → Prop) : Prop :=
  ∀ (I : Type u) (Y : I → Type u) [∀ i, Group (Y i)],
    (∀ i, Cardinal.mk (Y i) ≤ c) →
    (∀ (G : Type u) [Group G], Cardinal.mk G = c → P G →
      ∃ i, ∃ m : G →* Y i, Function.Injective m) → 2 ^ d ≤ Cardinal.mk I

def ExLower (c d : Cardinal.{u}) (m : ℕ) : Prop :=
  Lower c d (fun G _ => Three G ∧ Exact m G)

end IU.Root.Ch17.JointGroups.Boundary.Small
