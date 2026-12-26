import MBV.BdJoin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {κ : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}
  {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}
  {d : ∀ i, Factor (A.ν i)}

/-- The singular displays for one supplied family of orders. All names,
covers and numbers use its pointwise product and the same set of sites. -/
theorem singular_displays (h : Mixed A S gch d) (hκ : κ.IsSingular)
    (pc : ProductConclusions A S d) (tf : TailFunctions (ProductOrder d)) :
    RootValencies A S (ProductOrder d) ∧ FixedValencies (ProductOrder d) ∧
    TailResults A S (ProductOrder d) ∧ BoundedValencies A S (ProductOrder d) ∧
    ValencySpectrum A S (ProductOrder d) ∧ BipSpectrum A S (ProductOrder d) ∧
    ForestResults (ProductOrder d) ∧ ForestSpectrum (ProductOrder d) := by
  have root := pc.root_valencies hκ gch
  have fixed := pc.fixed_valencies hκ gch
  have tail := h.tail_results hκ pc tf root fixed
  have bounded := pc.bounded_valency tf hκ gch
  have vals := valency_spectrum pc.inhabited root fixed bounded
  have bip := pc.bip_spectrum root vals hκ gch
  have fr := pc.forest_results hκ gch
  exact ⟨root,fixed,tail,bounded,vals,bip,fr,pc.forest_spectrum fr hκ gch⟩

#check singular_displays
#print axioms singular_displays
end MixedBV
end
