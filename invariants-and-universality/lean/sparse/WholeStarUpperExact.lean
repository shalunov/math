module
public import FiniteLadderPaletteCatalogueExact
public import Ch17BoundedComponentsExact
public import WholeStarLowerExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.BlockIncidence.WholeStar.Body
open OpenMenu MenuNormalization MenuTail MenuTheorem OpenReceiver.Bank IU.ValencyUpper CompleteBody OrdinalFans
noncomputable section
variable {P : Palette.{u}} {m κ b q : Cardinal.{u}}

def widen_conversion {X Y : Type u} (e : X ↪ Y) (C : ScaleConversion X P κ m b) :
    ScaleConversion Y P κ m b where
  request M := smallImage e (C.request M)
  receive T := C.receive (smallPreimage e T)
  covers M T h := C.covers M (smallPreimage e T) (fun x hx => h ⟨x,hx,rfl⟩)

theorem ladder_is_singular (hm : ℵ₀ ≤ m) : (ladder m).IsSingular := by
  obtain ⟨α,rfl⟩ := Cardinal.mem_range_aleph_iff.mpr hm
  exact ladder_singular α

theorem ladder_bounds_degrees (hm : ℵ₀ ≤ m) : Cardinal.mk (InfLevel (ladder m)) ≤ m := by
  obtain ⟨α,rfl⟩ := Cardinal.mem_range_aleph_iff.mpr hm
  exact ladder_degree_indices α

theorem whole_upper_high (hP : PaletteBounded P m) (hm : ℵ₀ ≤ m) (hBig : ladder m < 2 ^ m)
    (hq : WholeMinimum m (ladder m) ≤ q) : MenuInternalCover P m (ladder m) q := by
  let X := Set (Pos m)
  let Y := BaseCode (ladder m) m
  have hX : Cardinal.mk X = 2 ^ m := fans_count hm
  have hY : Cardinal.mk Y ≤ 2 ^ m :=
    diagram_card_le hm (Cardinal.mk_ord_toType m).le (ladder_bounds_degrees hm)
  let e : Y ↪ X := Classical.choice ((Cardinal.le_def _ _).mp (hY.trans_eq hX.symm))
  have hK := ladder_is_singular hm
  have hs : Order.succ m < ladder m := rank_lt_ladder m 0
  refine tail_cof_upper_internal hK (sourceTwoLe hm) (Order.lt_succ m) (hm.trans (Order.le_succ m)) hs q ?_
  refine ladder_product_from_palette hm hX hBig (fun d =>
    widen_conversion e (high_palette_converter hP hm rfl ((Order.lt_succ m).trans_le d.property) d.val.value_lt)) ?_
  exact (orderCof_le_iff_cofinalAt q).mp hq

theorem whole_upper_low (hP : PaletteBounded P m) (hm : ℵ₀ ≤ m) (hSmall : 2 ^ m < ladder m) :
    MenuInternalCover P m (ladder m) 1 := by
  obtain ⟨α,rfl⟩ := Cardinal.mem_range_aleph_iff.mpr hm
  have hIndex : (α + Ordinal.omega0).card ≤ ℵ_ α := by
    rw [Ordinal.card_add,Ordinal.card_omega0]
    exact (add_le_add α.card_le_aleph (Cardinal.aleph0_le_aleph α)).trans_eq
      (Cardinal.add_eq_self (Cardinal.aleph0_le_aleph α))
  rw [ladder_aleph] at hSmall ⊢
  exact bounded_palette_one (α + Ordinal.omega0) (ladder_aleph α ▸ ladder_singular α)
    hP hm hIndex hSmall

theorem whole_upper (hP : PaletteBounded P m) (hm : ℵ₀ ≤ m) (hq : WholeMinimum m (ladder m) ≤ q) :
    MenuInternalCover P m (ladder m) q := by
  rcases continuum_dichotomy hm with h|h
  · have hN : Nonempty (SmallSubset (Set (Pos m)) (ladder m)) :=
      ⟨⟨∅,by simp⟩⟩
    have hMin : (1 : Cardinal.{u}) ≤ WholeMinimum m (ladder m) :=
      Cardinal.one_le_iff_ne_zero.mpr Order.cof_ne_zero
    obtain ⟨F,hF,hCover⟩ := whole_upper_low hP hm h
    exact ⟨F,hF.trans (hMin.trans hq),hCover⟩
  · exact whole_upper_high hP hm h hq

#print axioms whole_upper_high
#print axioms whole_upper_low
#print axioms whole_upper
end
end IU.Root.BlockIncidence.WholeStar.Body
