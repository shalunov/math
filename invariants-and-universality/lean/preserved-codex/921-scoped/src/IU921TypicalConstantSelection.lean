import IU921Basis
import IU921MeasureProjection

open Set Filter MeasureTheory
open InvariantsUniversality.RowPermutation (Ω μ)

namespace InvariantsUniversality.TypicalConstantSelection

variable {P : Set (Ω × Baire)}

theorem choose_typical {L : Filter Ω} [L.NeBot] (h : OneSection L P)
    (hK : ∀ x, IsSigmaCompact (Prod.mk x ⁻¹' P))
    (hne : ∀ x, (Prod.mk x ⁻¹' P).Nonempty)
    (he : LightfaceDelta11 P → LightfaceSet (D L P)) :
    ∃ y : Baire, (∀ᶠ x in L, (x,y) ∈ P) ∧ (LightfaceDelta11 P → Hyperarithmetic y) := by
  obtain ⟨hk,hn⟩ := common_fibre h hK hne
  by_cases hp : LightfaceDelta11 P
  · obtain ⟨y,hy,hh⟩ := effective_basis (he hp) hk hn
    exact ⟨y,hy,fun _ => hh⟩
  · obtain ⟨y,hy⟩ := hn
    exact ⟨y,hy,fun e => (hp e).elim⟩

/-- Both effective selection assertions require only one typical section for each law. -/
theorem effective_of_sections
    (hK : ∀ x, IsSigmaCompact (Prod.mk x ⁻¹' P))
    (hne : ∀ x, (Prod.mk x ⁻¹' P).Nonempty)
    (hm : OneSection (ae μ) P) (hc : OneSection (residual Ω) P) :
    (∃ y : Baire, (∀ᵐ x ∂μ, (x, y) ∈ P) ∧ (LightfaceDelta11 P → Hyperarithmetic y)) ∧
    (∃ y : Baire, (∀ᶠ x in residual Ω, (x, y) ∈ P) ∧
       (LightfaceDelta11 P → Hyperarithmetic y)) := by
  let := RowCore.res_ne
  exact ⟨choose_typical hm hK hne (effective_measure hm),
    choose_typical hc hK hne (effective_category hc)⟩

theorem selection_of_pairs (P : Set (Ω × Baire))
    (hK : ∀ x, IsSigmaCompact (Prod.mk x ⁻¹' P))
    (hne : ∀ x, (Prod.mk x ⁻¹' P).Nonempty)
    (hm : PairLaw (ae (μ.prod μ)) P) (hc : PairLaw (residual (Ω × Ω)) P) :
    (∀ s : Ω → Baire, Measurable s →
      (∀ z : Ω, (z, s z) ∈ P) →
      (∀ᵐ p ∂μ.prod μ, (p.1, s p.2) ∈ P) ∧
      (∀ᶠ p in residual (Ω × Ω), (p.1, s p.2) ∈ P)) ∧
    (∃ y : Baire, (∀ᵐ x ∂μ, (x, y) ∈ P) ∧
       (LightfaceDelta11 P → Hyperarithmetic y)) ∧
    (∃ y : Baire, (∀ᶠ x in residual Ω, (x, y) ∈ P) ∧
       (LightfaceDelta11 P → Hyperarithmetic y)) := by
  obtain ⟨am,ac⟩ := fibres_of_pairs hm hc
  exact ⟨fun s _ hs => ⟨transfer hm s hs,transfer hc s hs⟩,effective_of_sections hK hne am ac⟩

/-- The common compact-label premise is explicit. No Borel-to-label producer
is imported by this module. -/
theorem selection_of_labels (P : Set (Ω × Baire))
    (hF : FieldInvariant F P)
    (hK : ∀ x, IsSigmaCompact (Prod.mk x ⁻¹' P))
    (hne : ∀ x, (Prod.mk x ⁻¹' P).Nonempty) (h : Labels P) :
    (∀ s : Ω → Baire, Measurable s →
      (∀ z : Ω, (z, s z) ∈ P) →
      (∀ᵐ p ∂μ.prod μ, (p.1, s p.2) ∈ P) ∧
      (∀ᶠ p in residual (Ω × Ω), (p.1, s p.2) ∈ P)) ∧
    (∃ y : Baire, (∀ᵐ x ∂μ, (x, y) ∈ P) ∧
       (LightfaceDelta11 P → Hyperarithmetic y)) ∧
    (∃ y : Baire, (∀ᶠ x in residual Ω, (x, y) ∈ P) ∧
       (LightfaceDelta11 P → Hyperarithmetic y)) := by
  obtain ⟨hm,hc⟩ := pairs_of_labels hF hne h
  exact selection_of_pairs P hK hne hm hc

end InvariantsUniversality.TypicalConstantSelection
