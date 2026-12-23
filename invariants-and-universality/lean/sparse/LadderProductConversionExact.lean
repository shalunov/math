module
public import FiniteLadderCoordinatesExact
public import SmallCoverMenus

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.BlockIncidence.WholeStar.Body
open OpenMenu MenuNormalization MenuTail MenuTheorem IU.ValencyUpper
noncomputable section
variable {P : Palette.{u}} {m q : Cardinal.{u}} {X : Type u}

/-- A bounded demand and one genuine receiving menu at a fixed packet scale. -/
structure ScaleConversion (X : Type u) (P : Palette.{u}) (κ m b : Cardinal.{u}) where
  request : Menu (Packet P κ m b) b → SmallSubset X b
  receive : SmallSubset X b → Menu (Packet P κ m b) b
  covers : ∀ M T, (request M).val ⊆ T.val → M ≤ receive T

theorem ladder_product_from_palette (hM : ℵ₀ ≤ m) (hX : Cardinal.mk X = 2 ^ m)
    (hBig : ladder m < 2 ^ m)
    (C : ∀ d : BridgePacket.Tail (ladder m) (Order.succ m),
      ScaleConversion X P (ladder m) m d.val.value)
    (hc : GlobalSubsetCover X (ladder m) (ladder m) q) :
    Order.cof (ProductAt P (ladder m) m (Order.succ m)) ≤ q := by
  let I := BridgePacket.Tail (ladder m) (Order.succ m)
  let b (i : I) := i.val.value
  have hI : Cardinal.mk I ≤ ℵ₀ := ladder_tail_count m
  have hmL : m ≤ ladder m := (mu_lt_rank m 0).le.trans (rank_lt_ladder m 0).le
  have hL : ℵ₀ ≤ ladder m := hM.trans hmL
  have hPow : ((2 : Cardinal.{u}) ^ m) ^ ℵ₀ = 2 ^ m := by
    rw [← Cardinal.power_mul,Cardinal.mul_eq_left hM hM Cardinal.aleph0_pos.ne']
  have hMenu : SmallMenuCover X I b (ladder m) q :=
    (finite_successor_menu_cover_iff m (ladder m) (ladder m) (2 ^ m) q X I b
      hM hX hBig ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hL) le_rfl hI
      (fun d => (Order.le_succ m).trans d.property) (fun d => d.val.value_lt.le)
      hPow rfl (ladder_tail_sup m)).mpr hc
  let req (M : ProductAt P (ladder m) m (Order.succ m)) :=
    fun d : I => (C d).request (M d)
  let ask (M : ProductAt P (ladder m) m (Order.succ m)) :
      {S : SmallMenu X I b // Cardinal.mk S.Union ≤ ladder m} :=
    ⟨req M,((Cardinal.mk_iUnion_le _).trans (mul_le_mul' (hI.trans hL)
        (ciSup_le' fun d => ((req M d).property).trans d.val.value_lt.le))).trans_eq
        (Cardinal.mul_eq_self hL)⟩
  let read (T : SmallMenu X I b) : ProductAt P (ladder m) m (Order.succ m) :=
    fun d => (C d).receive (T d)
  apply (orderCof_le_iff_cofinalAt q).mpr
  exact cofinalAt_of_coding ask read (fun M T h d => (C d).covers (M d) (T d) (h d)) q hMenu

#print axioms ladder_product_from_palette
end
end IU.Root.BlockIncidence.WholeStar.Body
