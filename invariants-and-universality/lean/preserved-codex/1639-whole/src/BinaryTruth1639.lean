import StageBits1639

/-! The binary price and all name-set budgets in the same product. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle

open IU1638

def BinaryTruth (B : Type) [CompleteBooleanAlgebra B] : Prop :=
  WleastTruth B 2 K K 2 Delta = ⊤ ∧
  ∀ p : B, ⊥ < p → WU p 2 K K 2 = Delta ∧
    ∀ τ, p ≤ WfamilyTruth B 2 K K 2 τ ↔ Delta ≤ τ

theorem binary_truth (h : GCH.{0}) {g : Gates} (a : First g) : BinaryTruth (All g.Full) := by
  have cc : IU1635.CC (g.Full × Columns) K := count_cc h a.chain _
  have hc := (product_preserves h a).1 Delta (second_regular.1.trans second_lt_third.le)
  let z : Tag := zeroSlot second_regular.1
  let d := bitSlotEquiv no
  have spec (p : All g.Full) (hp : ⊥ < p) (τ : Cardinal.{0}) :
      Budget p 2 K K (Slot 2) τ ↔ Delta ≤ τ := by
    rw [← budget_bits_iff]
    constructor
    · intro hb
      exact succ_two.ge.trans (binary_budget a.fusion cc hp hb)
    intro he
    obtain ⟨J,hJ,H,hH⟩ := product_bits h a p
    exact ⟨J,hJ.trans he,H,hH⟩
  refine ⟨WleastTruth_top z d hc spec,fun p hp => ?_⟩
  have he (τ) := (family_iff_Budget z d).trans (spec p hp τ)
  refine ⟨?_,he⟩
  rw [WU_eq_family z d]
  exact IsLeast.csInf_eq (show IsLeast {τ | p ≤ WfamilyTruth (All g.Full) 2 K K 2 τ} Delta
    from ⟨(he _).mpr le_rfl,fun τ hτ => (he τ).mp hτ⟩)

end IU1639.NamedGroup.Successive
