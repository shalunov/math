module
public import JointGroupsOliveReflectionExact

@[expose] public section
open scoped Classical Cardinal
open Order Ordinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def SealedIntervalReflection {X Y : Type u} [LinearOrder X]
    (e : Y ↪ X) (phi : Bool → Y → Y → Prop) (a : X → Y) (γ : X) : Prop :=
  (∀ i < γ, e (a i) < γ) ∧
    (∀ (z : Y) (i k : X) (b : Bool), e z < γ → i < γ → i < k →
      phi b z (a k) → ∃ j, i < j ∧ j < γ ∧ phi b z (a j))

theorem sealedIntervalReflection_club {c : Cardinal.{u}} {Y : Type u} (hc : c.IsRegular)
    (hn : ℵ₀ < c) (e : Y ↪ IntervalOrdinal c) (phi : Bool → Y → Y → Prop)
    (a : IntervalOrdinal c → Y) :
    ∃ E : Set _, IsClub E ∧ ∀ γ ∈ E, SealedIntervalReflection e phi a γ := by
  obtain ⟨E,hE,h₁,h₂⟩ := intervalReflectionClub hc hn e phi a
  exact ⟨E,hE,fun γ hγ => ⟨h₁ γ hγ,h₂ γ hγ⟩⟩

theorem intervalPair_excludes {c d : Cardinal.{u}} {Y : Type u} (e : Y ↪ IntervalOrdinal c)
    (phi : Bool → Y → Y → Prop) (psi : Y → Y → Y → Prop) (hex : IntervalExclusion phi psi)
    (k : IntervalOrdinal c → IntervalOrdinal c) (hk : Function.Injective k)
    (L : IntervalOrdinal c → IntervalOrdinal d → IntervalOrdinal c)
    (hL : ∀ j, StrictMono (L j)) (hAbove : ∀ i x, L i x < k i)
    (s₀ s₁ : IntervalOrdinal d → Bool) (i : IntervalOrdinal c) (ξ : IntervalOrdinal d)
    (h₀ : s₀ ξ = false) (h₁ : s₁ ξ = true)
    (a₀ a₁ : IntervalOrdinal c → Y)
    (ha₀ : IntervalRealizes phi psi (intervalBitTable k L s₀) a₀)
    (ha₁ : IntervalRealizes phi psi (intervalBitTable k L s₁) a₁)
    (hl : IsSuccLimit (L i (Order.succ ξ) : Ordinal.{u}))
    (hLo : L i ξ < L i (Order.succ ξ))
    (hR₀ : SealedIntervalReflection e phi a₀ (L i (Order.succ ξ)))
    (hR₁ : SealedIntervalReflection e phi a₁ (L i (Order.succ ξ)))
    (hd : a₀ (k i) = a₁ (k i)) : False := by
  let γ := L i (Order.succ ξ)
  have hγk : γ < k i := hAbove i (Order.succ ξ)
  obtain ⟨a,ha,ha'⟩ := interval_between_limit hLo hl
  have hbitA := (intervalBitTable_on k hk L hL s₀ a i ξ ⟨ha,ha'.le⟩).trans h₀
  have hA : phi false (a₀ a) (a₁ (k i)) := by
    have h := ha₀.1 (ha'.trans hγk)
    rw [hbitA,hd] at h
    exact h
  obtain ⟨b,hab,hb',hab'⟩ := hR₁.2 (a₀ a) a (k i) false (hR₀.1 a ha') ha'
    (ha'.trans hγk) hA
  have hbitB := (intervalBitTable_on k hk L hL s₁ b i ξ ⟨ha.trans hab,hb'.le⟩).trans h₁
  have hB : phi true (a₁ b) (a₀ (k i)) := by
    have h := ha₁.1 (hb'.trans hγk)
    rw [hbitB,← hd] at h
    exact h
  obtain ⟨c',hbc,hc',hbc'⟩ := hR₀.2 (a₁ b) b (k i) true (hR₁.1 b hb') hb'
    (hb'.trans hγk) hB
  have hZ : ∀ t ∈ Set.Icc a c', intervalBitTable k L s₀ t (k i) = false := by
    intro t ht
    exact (intervalBitTable_on k hk L hL s₀ t i ξ ⟨ha.trans_le ht.1,ht.2.trans hc'.le⟩).trans h₀
  exact hex _ _ _ _ hab' hbc' hB (ha₀.2 (hab.trans hbc) (hc'.trans hγk) hZ)

#print axioms intervalPair_excludes
end
end IU.Root.Ch17.JointGroups
