module
public import BoundedBankCofStep
public import BoundedBodyCatalogueExact
public import SmallCoverMenus

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.BlockIncidence.WholeStar.Body
open OpenMenu MenuNormalization MenuTail MenuTheorem OpenReceiver.Bank IU.ValencyUpper
noncomputable section
variable {P : Palette.{u}} {m b : Cardinal.{u}}

theorem menus_cof (α : Ordinal.{u}) {Q : Type u} [Preorder Q] {c q : Cardinal.{u}}
    (hM : ℵ₀ ≤ m) (hI : α.card ≤ m) (hmq : m ≤ q)
    (hc : c < ℵ_ α) (hmc : m ≤ c) (hp : c ^ m = c) (h : Order.cof Q ≤ c) :
    Order.cof (Menu Q q) ≤ c := by
  obtain ⟨C,hC,co⟩ := (orderCof_le_iff_cofinalAt c).mp h
  have hCov : HasSmallCover C q c := by
    by_cases hq : Cardinal.mk C ≤ q
    · exact hasSmallCover_full hq ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans (hM.trans hmc))
    · apply hasSmallCover_mono ((Cardinal.power_le_power_right hC).trans_eq hp)
      exact small_covers_of_aleph_index α m q (Cardinal.mk C) hM hI hmq (le_of_lt (lt_of_not_ge hq))
        (hC.trans_lt hc) C rfl
  obtain ⟨J,S,hJ,hs⟩ := hasSmallCover_iff_family.mp hCov
  let out (j : J) : Menu Q q := ⟨Subtype.val '' (S j).val,Cardinal.mk_image_le.trans (S j).property⟩
  apply (orderCof_le_iff_cofinalAt c).mpr
  refine ⟨Set.range out,Cardinal.mk_range_le.trans hJ,?_⟩
  intro A
  have pick (x : A.items) : ∃ y : C, x.val ≤ y.val := by
    obtain ⟨y,hy,hxy⟩ := co x.val
    exact ⟨⟨y,hy⟩,hxy⟩
  let f (x : A.items) : C := (pick x).choose
  let R : SmallSubset C q := ⟨Set.range f,Cardinal.mk_range_le.trans A.bound⟩
  obtain ⟨j,hj⟩ := hs R
  refine ⟨out j,⟨j,rfl⟩,?_⟩
  intro x hx
  let a : A.items := ⟨x,hx⟩
  exact ⟨(f a).val,⟨f a,hj ⟨a,rfl⟩,rfl⟩,(pick a).choose_spec⟩

theorem bounded_palette_cofinality (α : Ordinal.{u}) (hP : PaletteBounded P m)
    (hM : ℵ₀ ≤ m) (hIndex : α.card ≤ m) (hBig : (2 : Cardinal.{u}) ^ m < ℵ_ α)
    (hb : Order.succ m ≤ b) (hB : b < ℵ_ α) : Order.cof (Packet P (ℵ_ α) m b) ≤ 2 ^ m := by
  let c : Cardinal.{u} := 2 ^ m
  let k := Order.succ m
  have hm : m < k := Order.lt_succ m
  have hK : k ≤ c := Order.succ_le_of_lt (Cardinal.cantor m)
  have hPow : c ^ m = c := by
    dsimp only [c]
    rw [← Cardinal.power_mul,Cardinal.mul_eq_self hM]
  have hTail : Cardinal.mk (BridgePacket.Tail (ℵ_ α) k) ≤ m :=
    (count_tail (hM.trans hm.le)).trans hIndex
  change Order.cof (Packet P (ℵ_ α) m b) ≤ c
  change k ≤ b at hb
  revert hb hB
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro hB hb
    by_cases h : b = k
    · subst b
      apply (orderCof_le_iff_cofinalAt c).mpr
      refine cofinalAt_of_coding (S := fun (A B : SmallBodies P (ℵ_ α) m k m) => A.val ≤ B.val) (fun A : Packet P (ℵ_ α) m k => (⟨A,fun t => palette_packet_size hP A t⟩ :
          SmallBodies P (ℵ_ α) m k m)) Subtype.val (fun _ _ h => h) c ?_
      exact body_catalogue hM (hM.trans hm.le) le_rfl ((level_card_le α).trans hIndex)
    · have hkb : k < b := lt_of_le_of_ne hb (Ne.symm h)
      refine from_choiceBound hP hM hm hkb hB hK ((Cardinal.mk_subtype_le _).trans hTail) hPow ?_
      intro d
      have hqd : k ≤ d.val.val.value := d.val.property
      exact menus_cof α hM hIndex (hm.le.trans hqd) hBig (hm.le.trans hK) hPow
        (ih _ d.property (d.property.trans hB) hqd)

#print axioms menus_cof
#print axioms bounded_palette_cofinality
end
end IU.Root.BlockIncidence.WholeStar.Body
