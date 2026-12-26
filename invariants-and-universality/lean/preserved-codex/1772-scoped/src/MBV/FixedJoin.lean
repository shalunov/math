import MBV.FixedObstruction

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

/-- Fixed-point part of the valency display. The hypothesis is literally
aleph indexed by the initial ordinal of the singular cardinal. -/
def FixedValencies (P : Type u) [Preorder P] : Prop :=
  ∀ ρ : Cardinal.{u}, ρ.IsSingular → ℵ_ ρ.ord = ρ →
    Nonempty (Levels ρ) ∧ ∀ l : Levels ρ,
      FixedNamedMiss P l ∧ NamedValLower P l ∧
      namedValNumber l (⊤ : PosetRO P) = succ ρ ∧
      (∀ c : PosetRO P, c ≠ ⊥ → namedValNumber l c = succ ρ) ∧
      (∀ p : P, valNumber l p = succ ρ) ∧ globalValNumber (P := P) l = succ ρ

/-- Apply the existing host upper bound to the new obstruction for this
specific product. No cofinality of selected successors is needed. -/
theorem ProductConclusions.fixed_valencies {d : ∀ i, Factor (A.ν i)}
    (pc : ProductConclusions A S d) (hκ : κ.IsSingular)
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a) :
    FixedValencies (ProductOrder d) := by
  intro ρ hr hfix
  refine ⟨levels_exist hr,?_⟩
  intro l
  have low := fixed_product_lower hκ gch d hr hfix l
  have bank := ordinary_bank (A := A) hκ d gch ρ hr.aleph0_le
    (fun i e => hr.not_isRegular (e ▸ A.regular i))
  have full : (⊤ : PosetRO (ProductOrder d)) ≠ ⊥ := by
    intro e
    obtain ⟨p⟩ := pc.inhabited
    exact (condition_le_iff p ⊥).mp (le_top.trans_eq e)
  have actual := named_val_number hr.aleph0_le l bank low
  exact ⟨fixed_product_named_miss hκ gch d hr hfix l,named_val_lower l low,
    actual ⊤ full,actual,val_number hr.aleph0_le l bank low,
    global_val_number hr.aleph0_le l bank low pc.inhabited⟩

/-- Read the successor branch of the printed disjunction for v,
using the two lower bounds on a single product. -/
theorem FixedValencies.successor_case {P : Type u} [Preorder P]
    (fixed : FixedValencies P) (root : RootValencies A S P)
    {ρ : Cardinal.{u}} (hr : ρ.IsSingular)
    (h : ℵ_ ρ.ord = ρ ∨ BadCofinal A S ρ) (l : Levels ρ) :
    NamedValLower P l ∧ namedValNumber l (⊤ : PosetRO P) = succ ρ ∧
      (∀ c : PosetRO P, c ≠ ⊥ → namedValNumber l c = succ ρ) ∧
      (∀ p : P, valNumber l p = succ ρ) ∧ globalValNumber (P := P) l = succ ρ := by
  rcases h with hfix | bad
  · exact ((fixed ρ hr hfix).2 l).2
  exact ((root ρ hr).2 l).2.2.1 bad

#print FixedValencies
#check FixedValencies.successor_case
#print axioms ProductConclusions.fixed_valencies
#print axioms FixedValencies.successor_case
end MixedBV
end
