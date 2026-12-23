module
public import InfiniteMenuIndexExact
public import CommonRootContextLowerExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.BlockIncidence.MenuTheorem
open MenuTail OpenMenu MenuNormalization
open IU.ValencyUpper
noncomputable section
variable (α : Ordinal.{u}) {m : Cardinal.{u}} {P : Palette.{u}}
abbrev scaleCount (α : Ordinal.{u}) : Cardinal.{u} := α.card + ℵ₀
local notation "lam₀" => ℵ_ α
local notation "χ₀" => scaleCount α
local notation "baseCut" => Order.succ (max m χ₀)
abbrev packetFamily (P : Palette.{u}) (κ m : Cardinal.{u}) (d : InfLevel κ) := Packet P κ m d.val.value
abbrev infiniteValue {κ : Cardinal.{u}} (d : InfLevel κ) := d.val.value

theorem menuMinimum_lower (hLam : (lam₀).IsSingular) (h₂ : 2 ≤ m)
    (h : max m χ₀ < lam₀) (q : Cardinal.{u}) (hC : MenuInternalCover P m lam₀ q) :
    menuMinimum P lam₀ m χ₀ ≤ q := by
  have hk : baseCut < lam₀ := hLam.isSuccLimit.succ_lt h
  let d := DegreeCode.encode lam₀ baseCut hk
  have hd : d.value = baseCut := DegreeCode.value_encode lam₀ baseCut hk
  have hInf : ℵ₀ ≤ χ₀ := le_add_self
  have hχ : χ₀ < d.value := (le_max_right m χ₀).trans_lt ((Order.lt_succ _).trans_eq hd.symm)
  have hm : m < d.value := (le_max_left m χ₀).trans_lt ((Order.lt_succ _).trans_eq hd.symm)
  have hTail : Cardinal.mk (BridgePacket.Tail lam₀ d.value) ≤ χ₀ :=
    (count_tail (α:=α) (hInf.trans hχ.le)).trans le_self_add
  have hR := router_cof_lower d h₂ hInf hχ hm hTail q hC
  have hQ := internal_cover_nonempty d h₂ hInf hχ hm hTail q hC
  have hL : menuMinimum P lam₀ m χ₀ ≤ Order.cof (InfProduct P lam₀ m d.value) := by
    let k : Cutoff baseCut lam₀ := ⟨d.value,hd.symm.le,d.value_lt⟩
    exact ciInf_le' (fun k : Cutoff baseCut lam₀ => Order.cof (InfProduct P lam₀ m k.val)) k
  exact absorb_root_contexts (packetFamily P lam₀ m) infiniteValue baseCut lam₀ hLam hk (fun d => d.property) q hQ
    (hL.trans ((product_cof_eq P (hInf.trans hχ.le)).trans_le hR))

theorem uni_val_menus_graph (hLam : (lam₀).IsSingular) (h₂ : 2 ≤ m)
    (h : max m χ₀ < lam₀) (q : Cardinal.{u}) :
    (MenuInternalCover P m lam₀ q ↔ menuMinimum P lam₀ m χ₀ ≤ q) ∧
    (MenuArbitraryCover P m lam₀ q ↔ menuMinimum P lam₀ m χ₀ ≤ q) := by
  have hI : ℵ₀ ≤ χ₀ := le_add_self
  have hInt : MenuInternalCover P m lam₀ q ↔ menuMinimum P lam₀ m χ₀ ≤ q :=
    ⟨menuMinimum_lower α hLam h₂ h q,menuMinimum_upper hLam h₂ hI h⟩
  exact ⟨hInt,(menu_arbitrary_iff_internal P m lam₀ hLam.aleph0_le h₂ q).trans hInt⟩

theorem uni_val_menus_one (hLam : (lam₀).IsSingular) (h₂ : 2 ≤ m) (h : max m χ₀ < lam₀) :
    MenuInternalCover P m lam₀ 1 ↔
      ∃ k : Cardinal.{u}, max m χ₀ < k ∧ k < lam₀ ∧
        ∀ d : BridgePacket.Tail lam₀ k, Order.cof (Packet P lam₀ m d.val.value) ≤ d.val.value := by
  have hh : baseCut < lam₀ := hLam.isSuccLimit.succ_lt h
  have hN : 1 ≤ menuMinimum P lam₀ m χ₀ :=
    tailMinimum_one_le (packetFamily P lam₀ m) infiniteValue baseCut lam₀ hh
  have hE := tailMinimum_one_iff (packetFamily P lam₀ m) infiniteValue baseCut lam₀ hh (fun d => d.property)
  refine (uni_val_menus_graph α hLam h₂ h 1).1.trans ?_
  refine (Iff.intro (fun h' => h'.antisymm hN) (fun h' => h'.le)).trans ?_
  refine hE.trans ?_
  constructor
  · rintro ⟨k,hk⟩
    have hl : max m χ₀ < k.val := (Order.lt_succ _).trans_le k.property.1
    refine ⟨k.val,hl,k.property.2,fun d => hk ⟨⟨d.val,?_⟩,d.property⟩⟩
    exact (show ℵ₀ ≤ χ₀ from le_add_self).trans (((le_max_right m χ₀).trans hl.le).trans d.property)
  · rintro ⟨k,hl,hK,hb⟩
    refine ⟨⟨k,(Order.succ_le_iff.mpr hl),hK⟩,fun d => hb ⟨d.val.val,d.property⟩⟩

#print axioms uni_val_menus_graph
#print axioms uni_val_menus_one
end
end IU.Root.BlockIncidence.MenuTheorem
