import Upper
import Variety

/-!
# Receiver for the omitted-host theorem

This file takes as explicit premises the two projections of §17.9.5
needed for §17.9.6. In the elementary abelian projection we forget
completeness of the omitted group. We retain the stronger conclusion
that the group weight or Banach density is at most θ.
-/

namespace FixedCardinal
open Cardinal Topology
open InvariantsUniversality.FamilyLeftCompletion InvariantsUniversality.ModelHistory
open scoped Topology
universe u

/-- Conjugation-invariant identity neighborhoods form a base. -/
def TGroup.InvariantBase (H : TGroup) : Prop :=
  ∀ U ∈ 𝓝 (1 : H.X), ∃ V ∈ 𝓝 (1 : H.X), V ⊆ U ∧
    ∀ a x : H.X, x ∈ V → a * x * a⁻¹ ∈ V

theorem TGroup.Abelian.invariant {H : TGroup} (h : H.Abelian) : H.InvariantBase := by
  intro U hU
  refine ⟨U,hU,Set.Subset.rfl,?_⟩
  intro a x hx
  rwa [h a x, mul_inv_cancel_right]

def Allowed (κ : Cardinal.{u}) (H : TGroup.{u}) : Prop :=
  WeightBound H.X κ ∧ (TopologicalSpace.MetrizableSpace H.X ∨ H.InvariantBase)

/-- The elementary abelian and real Banach omissions, both against lists
of Hausdorff topological groups. The prime is fixed before the guest. -/
structure Omission (κ θ : Cardinal.{u}) : Prop where
  prime : ∀ (I : Type u) (H : I → TGroup.{u}), #I < 2 ^ κ → (∀ i, Allowed κ (H i)) →
    ∀ q : ℕ, Nat.Prime q →
      ∃ G : TGroup.{u}, metricAbelianClass θ G ∧ (∀ x : G.X, x ^ q = 1) ∧
        ∀ i, ¬ (H i).Receives G
  real : ∀ (I : Type u) (H : I → TGroup.{u}), #I < 2 ^ κ → (∀ i, Allowed κ (H i)) →
    ∀ p : ℝ, 2 < p →
      ∃ G : Banach.{u}, Banach.Eligible θ p G ∧ ∀ i, ¬ (H i).Receives G.T

theorem weight_mono {X : Type u} [TopologicalSpace X] {θ κ : Cardinal.{u}}
    (h : WeightBound X θ) (hk : θ ≤ κ) : WeightBound X κ := by
  obtain ⟨S,hS,hb⟩ := h
  exact ⟨S,hS.trans hk,hb⟩

variable {κ θ : Cardinal.{u}}

/-- Any class admitting all the elementary abelian groups at one prime
inherits the lower bound, provided every host is allowed. -/
theorem group_lower (om : Omission κ θ) (hθ : θ ≤ κ)
    (C : TGroup.{u} → Prop) (hc : ∀ H, C H → Allowed κ H)
    (q : ℕ) (hq : Nat.Prime q)
    (hg : ∀ G, metricAbelianClass κ G → (∀ x : G.X, x ^ q = 1) → C G)
    (I : Type u) (H : I → TGroup.{u}) (hH : Covers C TGroup.Receives H) :
    2 ^ κ ≤ #I := by
  by_contra! hlt
  obtain ⟨G, ⟨hw,hm,ha⟩, he, hmiss⟩ :=
    om.prime I H hlt (fun i => hc _ (hH.1 i)) q hq
  obtain ⟨i,hi⟩ := hH.2 G (hg G ⟨weight_mono hw hθ,hm,ha⟩ he)
  exact hmiss i hi

theorem banach_lower (om : Omission κ θ) (hθ : θ ≤ κ) (hκ : ℵ₀ ≤ κ)
    {p : ℝ} (hp : 2 < p) (I : Type u) (H : I → Banach.{u})
    (hH : Covers (Banach.Eligible κ p) Banach.Receives H) :
    2 ^ κ ≤ #I := by
  by_contra! hlt
  have hh (i : I) : Allowed κ (H i).T := by
    obtain ⟨h₁,h₂⟩ := Banach.weight hκ (hH.1 i)
    exact ⟨h₁, Or.inl h₂⟩
  obtain ⟨G, ⟨⟨S,hd,hc⟩, hG⟩, hmiss⟩ := om.real I (fun i => (H i).T) hlt hh p hp
  obtain ⟨i, hi⟩ := hH.2 G ⟨⟨S,hd,hc.trans hθ⟩,hG⟩
  exact hmiss i (Banach.receives_iff.mp hi)

end FixedCardinal
