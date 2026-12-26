import Arithmetic1639
import Cut1639
import BinaryList1639
import UniformArrayPackingExact
import JointGroupsBinaryGraphExact
import JointGroupsLocalBitArrayExact

/-! §16.3.9. The graph of the preparation yields a ground decoder by
packing. In the extension only the larger bound is closed under countable
powers. The second packing below takes place at that larger bound. -/
set_option autoImplicit false
set_option warningAsError true
open Cardinal IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups
namespace IU1639
universe u
variable {κ δ : Cardinal.{u}}

theorem graph_bits (hk : ℵ₀ ≤ κ) (G : GraphCode κ)
    (hg : ∀ X : GraphCode κ, Nonempty (X.graph ↪g G.graph)) :
    ArrayNumber 2 κ κ Bitslot.{u} ≤ 1 := by
  apply (arrayCover_iff_number hk le_rfl 1).mp
  apply tableCover_to_array_cover
  exact ⟨{graphTable G}, (mk_singleton _).le,
    fun T => ⟨_,rfl,tableGraph_to_graphTable hk T G (hg _)⟩⟩

/-- The two packing steps in the preparation, with δ the old continuum. -/
theorem ground_packing (hc : (2 : Cardinal.{u}) ^ ℵ₀ = δ) (hκ : κ = Order.succ δ)
    (G : GraphCode κ) (hg : ∀ X : GraphCode κ, Nonempty (X.graph ↪g G.graph)) :
    κ ^ ℵ₀ = κ ∧ ArrayNumber 2 κ κ (Slot κ) ≤ 1 := by
  subst κ
  have hd : ℵ₀ ≤ δ := (cantor ℵ₀).le.trans_eq hc
  have hk := hd.trans (Order.le_succ δ)
  have hp := successor_power hd (theta_power le_rfl hc)
  have h := color_arity_reductions (le_refl 2) hk le_rfl
  refine ⟨hp,?_⟩
  rw [h.2.1 δ hd le_rfl le_rfl, h.1 ℵ₀ hk hp δ (((by simp : (2 : Cardinal.{u}) ≤ ℵ₀)).trans hd) hc.ge]
  exact graph_bits hk G hg

theorem enlarged_packing (hk : ℵ₀ ≤ κ) (h : κ ≤ δ) (hc : (2 : Cardinal.{u}) ^ ℵ₀ = δ)
    (hu : ArrayNumber 2 κ κ Bitslot.{u} ≤ δ) :
    ArrayCover 2 κ δ (Slot κ) 1 :=
  (color_pack_bits (le_refl 2) hk (hk.trans h) hk (theta_power le_rfl hc)
    (((by simp : (2 : Cardinal.{u}) ≤ ℵ₀)).trans hk) (h.trans_eq hc.symm) 1).mpr (tag_array hk h hu)

theorem binary_exact (hk : ℵ₀ ≤ κ) :
    ArrayNumber 2 κ κ Bitslot.{u} = δ ↔
    binaryList κ δ.ord ∧ ∀ τ : Ordinal.{u}, τ < δ.ord → ¬binaryList κ τ := by
  constructor
  · intro h
    refine ⟨(binaryList_iff hk _).mpr (h.trans (card_ord δ).symm).le,fun τ hτ hL => ?_⟩
    exact (lt_ord.mp hτ).not_ge (h.symm.trans_le ((binaryList_iff hk _).mp hL))
  · rintro ⟨h1,h2⟩
    refine le_antisymm (((binaryList_iff hk _).mp h1).trans_eq (card_ord δ))
      (le_of_not_gt fun hlt => ?_)
    exact h2 _ (ord_lt_ord.mpr hlt) ((binaryList_iff hk _).mpr (card_ord _).symm.le)
end IU1639
