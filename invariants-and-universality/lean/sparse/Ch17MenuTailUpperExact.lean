module
public import ActualCh17MenuUpperEmbedding
public import DefaultBridgeBankExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.MenuTheorem
open MenuNormalization MenuTail OpenReceiver OpenMenu BridgePacket
open MenuGuestComponents
noncomputable section
variable {P : Palette.{u}} {κ m k : Cardinal.{u}}
abbrev ProductAt (P : Palette.{u}) (κ m k : Cardinal.{u}) :=
  ∀ d : BridgePacket.Tail κ k, Menu (Packet P κ m d.val.value) d.val.value

def upperGraph (h₂ : 2 ≤ m) (hm : m < k) (hInf : ℵ₀ ≤ k) (hk : k < κ)
    (a : ProductAt P κ m k) : GraphCode κ :=
  let M := BridgePacket.fromMenuProduct h₂ hm hInf hk a
  let G := M.frame.gluedSystem.graph.induce (Demand.Admission.TargetCore (M:=M))
  GraphCode.ofGraph G ((Cardinal.mk_subtype_le _).trans (M.receiver_size (hInf.trans hk.le)))

theorem tail_cof_upper (hκ : κ.IsSingular) (h₂ : 2 ≤ m) (hm : m < k)
    (hInf : ℵ₀ ≤ k) (hk : k < κ) (q : Cardinal.{u})
    (h : Order.cof (ProductAt P κ m k) ≤ q) : MenuArbitraryCover P m κ q := by
  classical
  let request (G : Guest P m κ) : ProductAt P κ m k :=
    guestRequest G.val.val.graph hκ h₂ G.property G.val.property G.val.val.cardVertsLe k hk hInf hm
  apply cofinalAt_of_coding request (upperGraph h₂ hm hInf hk) ?_ q
    ((orderCof_le_iff_cofinalAt q).mp h)
  intro G a he
  let M := BridgePacket.fromMenuProduct h₂ hm hInf hk a
  let F := M.frame.gluedSystem.graph.induce (Demand.Admission.TargetCore (M:=M))
  have hs : Cardinal.mk (Demand.Admission.TargetCore (M:=M)) ≤ κ :=
    (Cardinal.mk_subtype_le _).trans (M.receiver_size hκ.aleph0_le)
  exact menuEmb_target_iso m (GraphCode.normalIso F hs)
    (actual_upper_embedding G.val.val.graph hκ h₂ G.property G.val.property G.val.val.cardVertsLe k hk hInf hm a he)

theorem tail_cof_upper_internal (hκ : κ.IsSingular) (h₂ : 2 ≤ m) (hm : m < k)
    (hInf : ℵ₀ ≤ k) (hk : k < κ) (q : Cardinal.{u})
    (h : Order.cof (ProductAt P κ m k) ≤ q) : MenuInternalCover P m κ q :=
  (menu_arbitrary_iff_internal P m κ hκ.aleph0_le h₂ q).mp (tail_cof_upper hκ h₂ hm hInf hk q h)

#print axioms tail_cof_upper
#print axioms tail_cof_upper_internal

end
end IU.Root.BlockIncidence.MenuTheorem
