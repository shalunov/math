module
public import RestrictedPacketCatalogueExact
public import SmallCoverMenus

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.BlockIncidence.WholeStar.Body
open OpenMenu MenuNormalization MenuTail MenuTheorem OpenReceiver.Bank IU.ValencyUpper CompleteBody
noncomputable section
variable {P : Palette.{u}} {κ m k c : Cardinal.{u}}

theorem below_succ_eq (d : Below (κ:=κ) (k:=k) (b:=Order.succ k)) :
    d.val.val.value = k :=
  (Order.le_of_lt_succ d.property).antisymm d.val.property

theorem from_predecessor_palette (hP : PaletteBounded P m) (hM : ℵ₀ ≤ m) (hm : m < k)
    (hb : Order.succ k < κ) (hc : k ≤ c)
    (G : Packet P κ m (Order.succ k) → Prop) (D : Packet P κ m k → Prop)
    (F : Set (Packet P κ m k))
    (hFD : ∀ A, D A → ∃ B ∈ F, A ≤ B)
    (hCover : HasSmallCover F k c)
    (hValid : ∀ A, G A → ∀ d : Below (κ:=κ) (k:=k) (b:=Order.succ k),
      ∀ a ∈ (sourceMenus A hM hm (Order.lt_succ k) hb (palette_packet_size hP A) d.val).items,
        D ((below_succ_eq d) ▸ a)) :
    ∃ T : Set (Packet P κ m (Order.succ k)), Cardinal.mk T ≤ c ∧
      ∀ A, G A → ∃ B ∈ T, A ≤ B := by
  obtain ⟨J,S,hJ,hS⟩ := hasSmallCover_iff_family.mp hCover
  let f (j : J) : Menu (Packet P κ m k) k :=
    ⟨Subtype.val '' (S j).val, Cardinal.mk_image_le.trans (S j).property⟩
  let C (d : Below (κ:=κ) (k:=k) (b:=Order.succ k)) :
      Set (Menu (Packet P κ m d.val.val.value) d.val.val.value) :=
    Set.range (fun j => (below_succ_eq d).symm ▸ f j)
  have hC (d : Below (κ:=κ) (k:=k) (b:=Order.succ k)) : Cardinal.mk (C d) ≤ c :=
    Cardinal.mk_range_le.trans hJ
  let sub : Subsingleton (Below (κ:=κ) (k:=k) (b:=Order.succ k)) :=
    ⟨fun d e => Subtype.ext (Subtype.ext (DegreeCode.value_injective
      ((below_succ_eq d).trans (below_succ_eq e).symm)))⟩
  let one (_ : Below (κ:=κ) (k:=k) (b:=Order.succ k)) : ULift.{u} Unit := ⟨()⟩
  have hf : Function.Injective one := fun _ _ _ => @Subsingleton.elim _ sub _ _
  have hPow : c ^ Cardinal.mk (Below (κ:=κ) (k:=k) (b:=Order.succ k)) ≤ c :=
    Cardinal.pow_le (hM.trans (hm.le.trans hc))
      (((Cardinal.mk_le_of_injective hf).trans_eq BridgePacket.tag_size).trans_lt
        (by simp : (1 : Cardinal.{u}) < ℵ₀))
  refine from_restricted_menus hP hM hm (Order.lt_succ k) hb hc hPow G C hC ?_
  intro A hA d
  let M := sourceMenus A hM hm (Order.lt_succ k) hb (palette_packet_size hP A) d.val
  have hp (a : M.items) : ∃ B : F, ((below_succ_eq d) ▸ a.val) ≤ B.val := by
    obtain ⟨B,hB,h⟩ := hFD _ (hValid A hA d a.val a.property)
    exact ⟨⟨B,hB⟩,h⟩
  let g (a : M.items) : F := (hp a).choose
  let W : SmallSubset F k := ⟨Set.range g,Cardinal.mk_range_le.trans
    (M.bound.trans_eq (below_succ_eq d))⟩
  obtain ⟨j,hj⟩ := hS W
  refine ⟨⟨(below_succ_eq d).symm ▸ f j,⟨j,rfl⟩⟩,?_⟩
  change M ≤ ((below_succ_eq d).symm ▸ f j : Menu _ _)
  have h (a : M.items) : (g a).val ∈ (f j).items :=
    ⟨g a,hj ⟨a,rfl⟩,rfl⟩
  have back {p : Cardinal.{u}} (he : p = k) {L : Menu (Packet P κ m p) p}
      {Q : Menu (Packet P κ m k) k} (g₀ : L.items → Packet P κ m k)
      (hg : ∀ a, g₀ a ∈ Q.items ∧ (he ▸ a.val) ≤ g₀ a) :
      L ≤ (he.symm ▸ Q : Menu _ _) := by
    cases he
    intro a ha
    exact ⟨g₀ ⟨a,ha⟩,(hg ⟨a,ha⟩).1,(hg ⟨a,ha⟩).2⟩
  exact back (below_succ_eq d) (fun a => (g a).val) (fun a => ⟨h a,(hp a).choose_spec⟩)

#print axioms from_predecessor_palette
end
end IU.Root.BlockIncidence.WholeStar.Body
