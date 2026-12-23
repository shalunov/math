module
public import Ch17MenuTailUpperExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.BlockIncidence.MenuTheorem
open MenuTail OpenMenu MenuNormalization
open IU.ValencyUpper
noncomputable section
variable {κ m k : Cardinal.{u}}
abbrev InfLevel (κ : Cardinal.{u}) := {d : DegreeCode κ // ℵ₀ ≤ d.value}

def level_bound (α : Ordinal.{u}) : InfLevel (ℵ_ α) ↪ α.ToType := by
  let f (d : InfLevel (ℵ_ α)) : Ordinal.{u} := (Cardinal.mem_range_aleph_iff.mpr d.property).choose
  have hf (d : InfLevel (ℵ_ α)) : ℵ_ (f d) = d.val.value :=
    (Cardinal.mem_range_aleph_iff.mpr d.property).choose_spec
  let o (d : InfLevel (ℵ_ α)) : α.ToType :=
    Ordinal.ToType.mk ⟨f d,Cardinal.aleph_lt_aleph.mp ((hf d).trans_lt d.val.value_lt)⟩
  refine ⟨o,?_⟩
  intro d e he
  have hEq : f d = f e := congrArg Subtype.val (Ordinal.ToType.mk.injective he)
  exact Subtype.ext (DegreeCode.value_injective ((hf d).symm.trans ((congrArg Cardinal.aleph hEq).trans (hf e))))

theorem level_card_le (α : Ordinal.{u}) :
    Cardinal.mk (InfLevel (ℵ_ α)) ≤ α.card :=
  (Cardinal.mk_le_of_injective (level_bound α).injective).trans_eq (Cardinal.mk_toType α)

theorem count_tail {α : Ordinal.{u}} (hk : ℵ₀ ≤ k) :
    Cardinal.mk (BridgePacket.Tail (ℵ_ α) k) ≤ α.card :=
  (Cardinal.mk_le_of_injective (f:=fun d : BridgePacket.Tail (ℵ_ α) k =>
    (⟨d.val,hk.trans d.property⟩ : InfLevel (ℵ_ α))) (fun _ _ h =>
      Subtype.ext (congrArg (fun u : InfLevel (ℵ_ α) => u.val) h))).trans (level_card_le α)

abbrev InfProduct (P : Palette.{u}) (κ m k : Cardinal.{u}) :=
  TailProduct (fun d : InfLevel κ => Packet P κ m d.val.value) (fun d => d.val.value) k

def productsIso (P : Palette.{u}) (hk : ℵ₀ ≤ k) :
    InfProduct P κ m k ≃o ProductAt P κ m k where
  toFun X d := X ⟨⟨d.val,hk.trans d.property⟩,d.property⟩
  invFun X d := X ⟨d.val.val,d.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_rel_iff' := by
    intro X Y
    constructor
    · intro h d
      exact h ⟨d.val.val,d.property⟩
    · intro h d
      exact h ⟨⟨d.val,hk.trans d.property⟩,d.property⟩

theorem product_cof_eq (P : Palette.{u}) (hk : ℵ₀ ≤ k) :
    Order.cof (InfProduct P κ m k) = Order.cof (ProductAt P κ m k) :=
  (productsIso P hk).cof_congr

def menuMinimum (P : Palette.{u}) (κ m χ : Cardinal.{u}) : Cardinal.{u} :=
  tailMinimum (fun d : InfLevel κ => Packet P κ m d.val.value) (fun d => d.val.value)
    (Order.succ (max m χ)) κ

theorem menuMinimum_upper {P : Palette.{u}} {χ q : Cardinal.{u}}
    (hκ : κ.IsSingular) (h₂ : 2 ≤ m) (hI : ℵ₀ ≤ χ)
    (h : max m χ < κ) (hq : menuMinimum P κ m χ ≤ q) : MenuInternalCover P m κ q := by
  obtain ⟨k,hk⟩ := tailMinimum_attained (fun d : InfLevel κ => Packet P κ m d.val.value)
    (fun d => d.val.value) (Order.succ (max m χ)) κ (hκ.isSuccLimit.succ_lt h)
  have hI' : ℵ₀ ≤ k.val := hI.trans ((le_max_right _ _).trans
    ((Order.lt_succ _).le.trans k.property.1))
  apply tail_cof_upper_internal hκ h₂ ((le_max_left _ _).trans_lt
    ((Order.lt_succ _).trans_le k.property.1)) hI' k.property.2 q
  rw [← product_cof_eq P hI']
  exact hk.trans_le hq

#print axioms count_tail
#print axioms menuMinimum_upper
end
end IU.Root.BlockIncidence.MenuTheorem
