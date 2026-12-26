import MBV.Diagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {κ θ : Cardinal.{u}}

/-- The simultaneous conclusions established about the very same product.
The final two valency and forest displays are outside this statement. -/
structure ProductConclusions (A : GroundScale κ θ) (S : Set (Index κ))
    (D : ∀ i, Factor (A.ν i)) : Prop where
  inhabited : Nonempty (ProductOrder D)
  preservation : Preserved (ProductOrder D)
  powers : FullPowers A D
  ordinary : FullGraphs A S D
  singular : ∀ ρ : Cardinal.{u}, ρ.IsSingular →
    ExactPower (ProductOrder D) ρ (succ ρ) ∧
    (∀ r, ℵ₀ ≤ r → r < ρ → ∃ t < ρ, ExactPower (ProductOrder D) r t) ∧
    UniversalCapped (ProductOrder D) ρ ∧
    (∃ t, ρ.ord.cof < t ∧ t < ρ ∧ ExactPower (ProductOrder D) t (succ t)) ∧
    (¬BadCofinal A S ρ ↔ ∃ t < ρ, ∀ b, t < b → b < ρ → ExactHosts (ProductOrder D) b 1) ∧
    (BadCofinal A S ρ → Diagonal A S (ProductOrder D) ρ)

theorem Mixed.product_conclusions {A : GroundScale κ θ} {S : Set (Index κ)}
    {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}
    {d : ∀ i, Factor (A.ν i)} (h : Mixed A S gch d) (hκ : κ.IsSingular) :
    ProductConclusions A S d := by
  have pw := h.full_powers hκ
  have gr := h.full_graphs hκ
  refine ⟨⟨fun i => Classical.choice (d i).nonempty⟩,product_preserved hκ d gch,pw,gr,?_⟩
  intro ρ hr
  obtain ⟨hs,ht⟩ := singular_powers pw hr
  exact ⟨hs,ht,h.universal_capped hκ hr,pw.gch_between hr,gr.tail hr,h.diagonal hκ⟩

#print axioms Mixed.product_conclusions
end MixedBV
end
