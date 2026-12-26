import MBV.CountHosts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {κ θ : Cardinal.{u}} {A : GroundScale κ θ}

variable {P : Type u} [Preorder P] {r a : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel (Cardinal.ord r))

theorem exact_single (hp : Nonempty P)
    (h : ∃ H : BooleanSimpleGraph B V, ∀ G, ∃ f, MapAt ⊤ G H f) :
    ExactHosts P r 1 ∧ ∃ H : Name B, UniversalName L H := by
  refine ⟨count_hosts hp ?_ ?_,single_name (ordLabel_inj _) h⟩
  · obtain ⟨H,hH⟩ := h
    refine ⟨PUnit.{u+1},mk_punit.le,fun _ => H,?_⟩
    intro G p
    obtain ⟨f,hf⟩ := hH G
    obtain ⟨z,hz⟩ := hf.to_global_named (ordLabel_inj _)
    exact ⟨p,le_rfl,PUnit.unit,z,hz p⟩
  · rintro J hj p ⟨H,hH⟩
    obtain ⟨_,_,j,_⟩ := hH (BooleanSimpleGraph.checkGraph (⊥ : SimpleGraph V)) p le_rfl
    exact hj.not_ge (Cardinal.one_le_iff_ne_zero.2 (Cardinal.mk_ne_zero_iff.2 ⟨j⟩))

def FullGraphs (a : GroundScale κ θ) (S : Set (Index κ)) (D : ∀ i, Factor (a.ν i)) : Prop :=
  (∀ i ∈ S, ExactHosts (ProductOrder D) (succ (a.ν i)) (succ (succ (a.ν i)))) ∧
  ∀ k : Cardinal.{u}, ℵ₀ ≤ k → (∀ i ∈ S, succ (a.ν i) ≠ k) →
    ExactHosts (ProductOrder D) k 1 ∧
      ∃ H : Name (PosetRO (ProductOrder D)), UniversalName (ordLabel k.ord) H

variable {S : Set (Index κ)} {d : ∀ i, Factor (A.ν i)}
    {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

theorem Mixed.full_graphs (h : Mixed A S gch d) (hκ : κ.IsSingular) :
    FullGraphs A S d := by
  refine ⟨negative_exact h hκ,?_⟩
  intro k hk hs
  apply exact_single ⟨fun i => Classical.choice (d i).nonempty⟩
  exact global_single fun p =>
    (cover_iff_matrix (ordLabel_inj _)).mp (h.positive hκ k hk hs p)

#print axioms exact_single
#print axioms Mixed.full_graphs
end MixedBV
end
