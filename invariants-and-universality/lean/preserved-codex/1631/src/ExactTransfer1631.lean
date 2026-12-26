import Tables1631
import Density1631

/-! Boundary of Universality, §16.3.1, Exact transfer (3117–3177).
The chapter fixes an infinite κ. All systems and ordinals are arbitrary
in their universe. No bound on the sizes of the fixed domains is used. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1631
open Cardinal IU1632 EastonBV EastonBV.Name EastonGround
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

namespace System
variable {S : System.{u}}

/-- The least size of a named covering set under the public Boolean
cardinality test, with value infinity in the absence of such a set. -/
def familyNumber (S : System.{u}) (κ : Cardinal.{u}) (p : B) : WithTop Cardinal.{u} :=
  number (fun τ => p ≤ S.familyTruth B κ τ.card)

theorem familyNumber_eq (hκ : ℵ₀ ≤ κ) (h : #(Index B (Color κ)) = κ)
    {p : B} (hp : ⊥ < p) : S.familyNumber κ p = S.v κ := by
  classical
  have e : (fun μ : Cardinal.{u} => p ≤ S.familyTruth B κ μ.ord.card) =
      (fun μ : Cardinal.{u} => S.ground κ μ.ord) := by
    funext μ
    rw [card_ord, family_eq_list hκ]
    exact propext (transfer hκ h hp)
  unfold familyNumber v number
  simp only [e]

/-- Universal quantification over positive conditions, even where a
list, labelling or target has the intended type only locally. -/
structure Exact (S : System.{u}) (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : Prop where
  ascend : ∀ τ, S.ground κ τ → ∃ L : Name B, S.coversTruth κ τ L = ⊤
  descend : ∀ (τ : Ordinal.{u}) (p : B), ⊥ < p → ∀ L, p ≤ S.coversTruth κ τ L → S.ground κ τ
  lists : ∀ (τ : Ordinal.{u}) (p : B), ⊥ < p → (p ≤ S.listTruth B κ τ ↔ S.ground κ τ)
  sets : ∀ μ, S.familyTruth B κ μ = S.listTruth B κ μ.ord
  equality : ∀ p : B, ⊥ < p → S.extensionNumber κ p = S.v κ ∧ S.familyNumber κ p = S.v κ
  attained : ∀ μ : Cardinal.{u}, S.v κ = ↑μ →
    (μ = 1 ∨ κ < μ) ∧ (cardinalCollapseTruth μ : B) = ⊥ ∧
    S.leastTruth B κ μ = ⊤ ∧ S.familyTruth B κ μ = ⊤ ∧
    ∀ τ : Ordinal.{u}, τ < μ.ord → S.listTruth B κ τ = ⊥
  unrepresentable : S.v κ = ⊤ ↔ S.impossible κ
  infinite : S.v κ = ⊤ →
    (∃ a : S.Target κ, (∀ F, ¬ represents F a) ∧
      ∀ τ, S.individual κ τ (groundArray B a) = ⊥) ∧
    (∀ τ, S.listTruth B κ τ = ⊥) ∧ (∀ J : Name B, S.atLength κ J = ⊥) ∧
    (∀ μ, S.familyTruth B κ μ = ⊥)

theorem exact_of_count (hκ : ℵ₀ ≤ κ) (h : #(Index B (Color κ)) = κ) (S : System.{u}) :
    S.Exact B κ where
  ascend := by
    rintro τ ⟨L,hL⟩
    exact ⟨_,ascList_top (zeroColor hκ) (codes h) L hL⟩
  descend := fun _ p hp _ hl =>
    ⟨_,descList_cover (compress hκ h p) (zeroColor hκ) hp hl⟩
  lists := fun _ _ hp => transfer hκ h hp
  sets := fun _ => family_eq_list hκ
  equality := fun _ hp => ⟨number_eq hκ h hp,familyNumber_eq hκ h hp⟩
  attained := by
    intro μ hv
    have gap := v_gap hκ hv
    obtain ⟨hg,hmin⟩ := v_spec hv
    refine ⟨gap,?_,least_top hκ h hv,(family_eq_list hκ).trans (ascent hκ h hg),
      fun τ hτ => negative hκ h (hmin τ hτ)⟩
    rcases gap with e | hμ
    · rw [e,one_preserved]
    · exact preserved hκ h μ hμ.le
  unrepresentable := v_top
  infinite := by
    intro hv
    obtain ⟨ha,hl,hn⟩ := infinity hκ h hv
    exact ⟨ha,hl,hn,fun μ => (family_eq_list hκ).trans (hl μ.ord)⟩

end System

structure Result (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : Prop where
  count : #(Index B (Color κ)) = κ
  size : #B ≤ κ
  independent : ∀ A : Set B, IsAntichainBV A → A.Nonempty → κ ^ #A = κ
  narrow : ∀ A : Set B, IsAntichainBV A → #A < κ.ord.cof
  cardinals : ∀ μ : Cardinal.{u}, κ ≤ μ → (cardinalCollapseTruth μ : B) = ⊥
  systems : ∀ S : System.{u}, S.Exact B κ
  tables : ∀ {I : Type u} [Nonempty I] (X : I → Type u) (τ : Ordinal.{u}) (p : B),
    ⊥ < p → (p ≤ (table X).listTruth B κ τ ↔ tableCover X κ τ)

theorem result_of_count (hκ : ℵ₀ ≤ κ) (h : #(Index B (Color κ)) = κ) : Result B κ where
  count := h
  size := size_le hκ h
  independent := power_of_antichain hκ h
  narrow := width hκ h
  cardinals := preserved hκ h
  systems := System.exact_of_count hκ h
  tables := fun X _ _ hp => table_transfer hκ h X hp

/-- Theorem 16.3.1, with both counting criteria and the ccc corollary
on the original forcing order as well as on a Boolean algebra. -/
theorem exactTransfer (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    (∀ (B : Type u) [CompleteBooleanAlgebra B],
      Nonempty (Quotient (forcedColorEq B κ) ≃ Index B (Color κ)) ∧
      (#(Index B (Color κ)) = κ → Result B κ) ∧
      (∀ [Nontrivial B], DensityLE B κ →
        ((∀ A : Set B, IsAntichainBV A → A.Nonempty → κ ^ #A = κ) → Result B κ) ∧
        (CCC B → κ ^ ℵ₀ = κ → Result B κ))) ∧
    (∀ (P : Type u) [Preorder P] [Nonempty P],
      DeltaCount.ChainCondition (Order.succ ℵ₀) (@SparseNames.Compatible P _) →
      (∃ D : Set P, #D ≤ κ ∧ SparseNames.DenseBelow (fun p => p ∈ D)) →
      κ ^ ℵ₀ = κ → Result (PosetRO P) κ) := by
  refine ⟨fun B _ => ⟨⟨partitionEquiv B κ⟩, result_of_count hκ, ?_⟩, ?_⟩
  · intro _ hd
    exact ⟨fun hpow => result_of_count hκ (count_of_density hκ hd hpow),
      fun hc hp => result_of_count hκ (count_of_ccc hκ hc hd hp)⟩
  · intro P _ _ hc hd hp
    exact result_of_count hκ (count_of_ccc_poset hκ hc hd hp)

end IU1631
end

#print axioms IU1631.System.v_gap
#print axioms IU1631.System.v_top
#print axioms IU1631.System.familyNumber_eq
#print axioms IU1631.System.exact_of_count
#print axioms IU1631.result_of_count
#print axioms IU1631.exactTransfer
