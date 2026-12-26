import MBV.FoValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
open scoped Classical
variable {κ : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}

/-- The forest field at fixed points and two bounds at every singular.
The receiver class and its metric are internal to the forest number. -/
def ForestResults (P : Type u) [Preorder P] : Prop :=
  ∀ ρ : Cardinal.{u}, ρ.IsSingular → Nonempty (Levels ρ) ∧ ∀ l : Levels ρ,
    (∃ J : Type u, #J ≤ succ ρ ∧ Wood.Cover l J (⊤ : PosetRO P)) ∧
    (∀ c : PosetRO P, c ≠ ⊥ → 1 ≤ Wood.number l c ∧ Wood.number l c ≤ succ ρ) ∧
    (ℵ_ ρ.ord = ρ → Wood.FixedMiss P l ∧ Wood.number l (⊤ : PosetRO P) = succ ρ ∧
      ∀ c : PosetRO P, c ≠ ⊥ → Wood.number l c = succ ρ)

theorem ProductConclusions.forest_results {d : ∀ i, Factor (A.ν i)}
    (pc : ProductConclusions A S d) (hκ : κ.IsSingular)
    (g : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a) :
    ForestResults (ProductOrder d) := by
  have hp : RegularProtection (ProductOrder d) := by
    intro _ _ hψ hlt
    exact product_protects (A := A) hκ g d hψ hlt
  have full : (⊤ : PosetRO (ProductOrder d)) ≠ ⊥ := by
    intro e
    obtain ⟨p⟩ := pc.inhabited
    exact (condition_le_iff p ⊥).mp (le_top.trans_eq e)
  intro ρ hr
  refine ⟨levels_exist hr,?_⟩
  intro l
  have bank := ordinary_bank (A := A) hκ d g ρ hr.aleph0_le
    (fun i e => hr.not_isRegular (e ▸ A.regular i))
  refine ⟨Wood.upper hr.aleph0_le l bank ⊤,fun c hc => (Wood.estimates hr l bank hc).1,?_⟩
  intro fix
  have low := Wood.fixed_miss hp hr fix l
  exact ⟨low,(Wood.estimates hr l bank full).2 low,fun _ hc => (Wood.estimates hr l bank hc).2 low⟩

#print ForestResults
#print axioms ProductConclusions.forest_results
end MixedBV
end
