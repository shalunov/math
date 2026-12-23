module
public import SingleCommonRootReadoutExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.MenuTheorem
open MenuNormalization MenuTail OpenReceiver OpenMenu CommonRootRouter HostMenuReadout
open CountablePackets IU.ValencyUpper
noncomputable section
variable {P : Palette.{u}} {κ m χ : Cardinal.{u}}
variable (d₀ : DegreeCode κ) (h₂ : 2 ≤ m) (hInf : ℵ₀ ≤ χ)
variable (hSmall : χ < d₀.value) (hm : m < d₀.value)
variable (hTail : Cardinal.mk (BridgePacket.Tail κ d₀.value) ≤ χ)

local notation "cut" => d₀.value
local notation "cut_lt" => d₀.value_lt
local notation "cut_inf" => hInf.trans hSmall.le

include h₂ hInf hSmall hm hTail in
theorem router_cof_lower (q : Cardinal.{u}) (h : MenuInternalCover P m κ q) :
    Order.cof (ProductAt P κ m cut) ≤ q * κ := by
  obtain ⟨s,hs,hC⟩ := h
  let X := Σ F : s, {x : F.val.val.val.verts // valency F.val.val.val.graph x ≤ χ}
  let reader (p : X) : ProductAt P κ m cut :=
    rootProduct p.1.val.val.val.graph p.1.val.property p.1.val.val.property
      cut_inf hm hSmall.le p.2.val p.2.property
  have hSize : Cardinal.mk X ≤ q * κ := by
    rw [Cardinal.mk_sigma]
    have hPart (F : s) : Cardinal.mk {x : F.val.val.val.verts //
        valency F.val.val.val.graph x ≤ χ} ≤ κ :=
      (Cardinal.mk_subtype_le _).trans F.val.val.val.cardVertsLe
    exact (Cardinal.sum_le_sum _ (fun _ => κ) hPart).trans (by
      rw [Cardinal.sum_const']
      exact mul_le_mul' hs le_rfl)
  apply (orderCof_le_iff_cofinalAt (q * κ)).mpr
  refine ⟨Set.range reader,Cardinal.mk_range_le.trans hSize,?_⟩
  intro a
  let M := BridgePacket.fromMenuProduct h₂ hm cut_inf cut_lt a
  let C := chart (κ:=κ) (k:=cut) P m χ h₂ hInf hSmall hTail
  have h₀ : M.cutoff ≤ cut := le_rfl
  let R := augmented M d₀ h₀ C
  let G := guest M d₀ h₀ C h₂
  obtain ⟨F,hF,he⟩ := hC G
  let e := GraphCode.normalIso R.frame.gluedSystem.graph (R.receiver_size ((cut_inf).trans (cut_lt).le))
  have hh : MenuEmb R.frame.gluedSystem.graph F.val.val.graph m :=
    menuEmb_source_iso F.val.val.graph e he
  obtain ⟨f,hM,hV,hS,hB⟩ := hh
  let x := f (centerGlobal M d₀ h₀ C)
  have hx : valency F.val.val.graph x ≤ χ := (hV _).symm.trans_le (center_bound M d₀ h₀ C)
  let t : X := ⟨⟨F,hF⟩,⟨x,hx⟩⟩
  refine ⟨reader t,⟨t,rfl⟩,?_⟩
  intro d p hp
  let z : M.MenuChoice d.val := ⟨p,BridgePacket.menu_in_bank h₂ hm cut_inf cut_lt a d hp⟩
  exact one_branch_in_readout F.val.val.graph F.property F.val.property M d₀ h₀ C
    hSmall.le f hV hS hB d z

include d₀ h₂ hInf hSmall hm hTail in
theorem internal_cover_nonempty (q : Cardinal.{u}) (h : MenuInternalCover P m κ q) :
    1 ≤ q := by
  obtain ⟨s,hs,hC⟩ := h
  let a : ProductAt P κ m cut := fun d => MenuTail.empty d.val.value
  let M := BridgePacket.fromMenuProduct h₂ hm cut_inf cut_lt a
  let C := chart (κ:=κ) (k:=cut) P m χ h₂ hInf hSmall hTail
  let G := guest M d₀ le_rfl C h₂
  obtain ⟨F,hF,_⟩ := hC G
  exact (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨F,hF⟩⟩)).trans hs

#print axioms router_cof_lower
#print axioms internal_cover_nonempty
end
end IU.Root.BlockIncidence.MenuTheorem
