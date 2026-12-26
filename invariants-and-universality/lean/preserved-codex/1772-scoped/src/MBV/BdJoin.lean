import MBV.BdOne
import MBV.BdPower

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

/-- Both forest values on the same Boolean algebra and degree scale.
No test on the selected successors occurs in this display. -/
def ForestSpectrum (P : Type u) [Preorder P] : Prop :=
  ∀ ρ : Cardinal.{u}, ρ.IsSingular → Nonempty (Levels ρ) ∧ ∀ l : Levels ρ,
    (ℵ_ ρ.ord = ρ → Wood.FixedMiss P l) ∧
    (ℵ_ ρ.ord ≠ ρ → Wood.OneForest P l) ∧
    let n := if ℵ_ ρ.ord = ρ then succ ρ else 1
    Wood.number l (⊤ : PosetRO P) = n ∧
      ∀ c : PosetRO P, c ≠ ⊥ → Wood.number l c = n

theorem ProductConclusions.forest_spectrum {d : ∀ i, Factor (A.ν i)}
    (pc : ProductConclusions A S d) (fr : ForestResults (ProductOrder d))
    (hκ : κ.IsSingular) (g : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a) :
    ForestSpectrum (ProductOrder d) := by
  have full : (⊤ : PosetRO (ProductOrder d)) ≠ ⊥ := by
    intro e
    obtain ⟨p⟩ := pc.inhabited
    exact (condition_le_iff p ⊥).mp (le_top.trans_eq e)
  intro ρ hr
  refine ⟨(fr ρ hr).1,?_⟩
  intro l
  obtain ⟨_,est,fx⟩ := (fr ρ hr).2 l
  refine ⟨fun fix => (fx fix).1,?_⟩
  dsimp only
  by_cases fix : ℵ_ ρ.ord = ρ
  · rw [ite_eq_left fix]
    exact ⟨fun nf => (nf fix).elim,(fx fix).2⟩
  rw [ite_eq_right fix]
  obtain ⟨θ,hi,small,size,_,_,bank⟩ := pc.body_cut hκ g hr fix
  have one := Wood.one_forest hi small size bank l
  refine ⟨fun _ => one,?_⟩
  obtain ⟨_,_,_,_,cov⟩ := one
  have eq (c : PosetRO (ProductOrder d)) (hc : c ≠ ⊥) :=
    Wood.one_of_cover (est c hc).1 (cov c)
  exact ⟨eq ⊤ full,eq⟩

#print ForestSpectrum
#print axioms ProductConclusions.forest_spectrum
end MixedBV
end
