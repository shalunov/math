module
public import PreparedBodyDemandExact
public import WholeDemandBudgetExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.CompleteBody
open OpenMenu PacketGraft MenuGraft MenuNormalization IU.ValencyUpper OrdinaryBlocks CountablePackets
open PacketCut PacketJoin MenuCut ActualVariableCut VariableSourcePacket ConeCoding OpenReceiver MenuTail
noncomputable section
variable {P : Palette.{u}} {κ m b k : Cardinal.{u}} (A : Packet P κ m b)
variable (hM : ℵ₀ ≤ m) (hm : m < k) (hk : k < b) (hb : b < κ)
variable (hC : ∀ t, Cardinal.mk (A.sys.members t) ≤ m)
local notation "U₀" => rootedSystem A
local notation "Rb" => rootedBridge A
local notation "Lc" => rootedLaws A (sourceTwoLe hM) (hM.trans (hm.le.trans hk.le)) hb hC
local notation "cn" => rootConn A
local notation "cf" => rootFree A
local notation "D₀" => sourceDemand A hM hm hk hb hC

abbrev sourceMenus (d : BridgePacket.Tail κ k) : Menu (Packet P κ m d.val.value) d.val.value :=
  (D₀).request d.val (source_atlevel_bound A hM hm hk hb hC d.val)

variable (a : MenuTheorem.ProductAt P κ m k)
local notation "M₀" => BridgePacket.fromMenuProduct (sourceTwoLe hM) hm (hM.trans hm.le) (hk.trans hb) a

theorem bank_default (d : BridgePacket.Tail κ k) :
    BridgePacket.defaultPacket P κ m d.val.value (sourceTwoLe hM) ((hM.trans hm.le).trans d.property) ∈
      (M₀).menu d.val := by
  unfold BridgePacket.fromMenuProduct
  dsimp only
  rw [dite_eq_left d.property]
  exact Set.mem_insert _ _

theorem bank_acceptance (hFit : ∀ (d : BridgePacket.Tail κ k), d.val.value < b →
    sourceMenus A hM hm hk hb hC d ≤ a d) :
    ∀ i : (D₀).Index, ∃ p ∈ (M₀).menu ((D₀).scale i), (D₀).pkt i ≤ p := by
  intro i
  let q := (D₀).scale i
  let d : BridgePacket.Tail κ k := ⟨q,source_scale_ge A hM hm hk hb hC i⟩
  by_cases h : q.value < b
  · have hh := hFit d h
    obtain ⟨p,hp,hc⟩ := hh ((D₀).pkt i) ⟨⟨i,rfl⟩,rfl⟩
    exact ⟨p,BridgePacket.menu_in_bank _ _ _ _ a d hp,hc⟩
  · exact ⟨_,bank_default hM hm hk hb a d,
      Body.two_point_dominate (high_source_two A hM hm hk hb hC i (le_of_not_gt h))
        (Body.default_two (sourceTwoLe hM) ((hM.trans hm.le).trans d.property)) ((hM.trans hm.le).trans d.property)⟩

def admitted (hFit : ∀ (d : BridgePacket.Tail κ k), d.val.value < b →
    sourceMenus A hM hm hk hb hC d ≤ a d) : (D₀).Admission (M₀) where
  output i :=
    let h := bank_acceptance A hM hm hk hb hC a hFit i
    ⟨h.choose,h.choose_spec.1⟩
  embed i := (bank_acceptance A hM hm hk hb hC a hFit i).choose_spec.2.some
  startBound d :=
    (Cardinal.mk_le_mk_of_subset (fun _ (h : _ ∧ _) => h.2)).trans
      (source_atlevel_bound A hM hm hk hb hC d)
  childBound := source_child_bound A hM hm hk hb hC

#print axioms admitted
end
end IU.Root.BlockIncidence.WholeStar.CompleteBody
