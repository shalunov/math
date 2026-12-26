import MBV.FixedMiss
import MBV.FixedStar

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {κ ρ : Cardinal.{u}} {A : GroundScale κ 0}
local notation "V" => DeltaCount.Stage ρ
local notation "L" => ordLabel ρ.ord

/-- One name works simultaneously against the entire list of arbitrary
receivers. The only context admitting an embedding into a valid receiver
is the zero element of the original regular-open algebra. -/
def FixedNamedMiss (P : Type u) [Preorder P] (l : Levels ρ) : Prop :=
  ∀ (J : Type u), #J ≤ ρ → ∀ Y : J → Name (PosetRO P),
    ∃ X, CapName l X ⊤ ∧ ∀ j (c : PosetRO P), GraphAt L c (Y j) →
      ∀ E, ValEmbeddingAt L c X (Y j) E → c = ⊥

variable (hκ : κ.IsSingular)
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (d : ∀ i, Factor (A.ν i)) (hr : ρ.IsSingular) (hfix : ℵ_ ρ.ord = ρ) (l : Levels ρ)
include hκ gch hr hfix

/-- The fixed-point obstruction of the printed proof, directly for the
full product of §17.7.2. The root groups are formed from J × Stage ρ.
There is no assumption about selected coordinates below ρ. -/
theorem fixed_product_miss :
    ∀ J : Type u, #J ≤ ρ →
      ∀ H : J → BooleanSimpleGraph (PosetRO (ProductOrder d)) V,
      ∃ X, Capped l X ∧ ∀ j (c : PosetRO (ProductOrder d)) (f : V → V → PosetRO (ProductOrder d)),
        ValMapAt c X (H j) f → c = ⊥ := by
  intro J hJ H
  have hp : RegularProtection (ProductOrder d) := by
    intro r ψ hψ h
    exact product_protects (A := A) hκ gch d hψ h
  obtain ⟨inj,hi,ht⟩ := fixed_palette hfix
  obtain ⟨a,skip⟩ := omit_root_palettes hp hr hi inj hJ H
  obtain ⟨X,hX,⟨R⟩⟩ := fixed_star hr l fixedDegree hi ht a
  exact ⟨X,hX,fun j _ _ hf => R.miss (skip j) hf⟩

theorem fixed_product_named_miss : FixedNamedMiss (ProductOrder d) l := by
  intro J hJ Y
  choose H he using fun j => receiver_matrix (ρ := ρ) (Y j)
  obtain ⟨G,hG,miss⟩ := fixed_product_miss hκ gch d hr hfix l J hJ H
  refine ⟨G.readGraph L,read_capped hG,?_⟩
  intro j c hY E hE
  have hX (x y : V) : c ⊓ G.bit x y =
      c ⊓ mem (pair (check (L x)) (check (L y))) (G.readGraph L) := by
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read L (ordLabel_inj _)]
  exact miss j c _ (ValEmbeddingAt.to_map_on (ordLabel_inj _) hX (he j c hY) hE)

theorem fixed_product_lower :
    ∀ J : Type u, #J ≤ ρ →
      ∀ H : J → BooleanSimpleGraph (PosetRO (ProductOrder d)) V,
      ∃ X, Capped l X ∧ ∀ j (p : ProductOrder d) (f : V → V → PosetRO (ProductOrder d)),
        ¬ValMapAt (condition p) X (H j) f := by
  intro J hJ H
  obtain ⟨X,hX,miss⟩ := fixed_product_miss hκ gch d hr hfix l J hJ H
  exact ⟨X,hX,fun j p f hf => (condition_le_iff p ⊥).mp (miss j _ f hf).le⟩

#check fixed_product_miss
#print FixedNamedMiss
#check fixed_product_named_miss
#print axioms fixed_product_miss
#print axioms fixed_product_named_miss
#print axioms fixed_product_lower
end MixedBV
end
