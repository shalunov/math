module
public import ActualBankPacketMapExact
public import BankFirstContextExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenReceiver.Bank
open IU.ValencyUpper PacketGraft
noncomputable section
variable {P : MenuNormalization.Palette.{u}} {κ m : Cardinal.{u}} (M : Bank P κ m) (d : DegreeCode κ)

def contextPoint (p : FirstContext M d) : M.frame.Points := M.frame.pointIn p.1.val p.2.1
def contextTag (p : FirstContext M d) : Graft.Tags (B:=M.localB) := ⟨p.1.val,p.2.2⟩

theorem context_for {a : M.Address} (ha : a.past = []) (hd : a.tip.q = d)
    (u : M.frame.Points) (t : Graft.Tags (B:=M.localB)) (hu : u.1 = a) (ht : t.1 = a) :
    ∃ c : FirstContext M d, contextPoint M d c = u ∧ contextTag M d c = t := by
  obtain ⟨i,x⟩ := u
  change i = a at hu
  subst i
  obtain ⟨i,t⟩ := t
  change i = a at ht
  subst i
  exact ⟨⟨⟨a,ha,hd⟩,x.val,t⟩,M.frame.point_owned x,rfl⟩

end
end IU.Root.BlockIncidence.OpenReceiver.Bank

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
local notation "hkI" => hM.trans hm.le
local notation "hkC" => hk.trans hb
variable (a : MenuTheorem.ProductAt P κ m k)
local notation "M₀" => BridgePacket.fromMenuProduct (sourceTwoLe hM) hm hkI hkC a
variable (hFit : ∀ (d : BridgePacket.Tail κ k), d.val.value < b →
    sourceMenus A hM hm hk hb hC d ≤ a d)
local notation "A₀" => admitted A hM hm hk hb hC a hFit
local notation "Q₀" => fullPacketMap A hM hm hk hb hC a hFit
abbrev startCode (k : Cardinal.{u}) (hk : k < κ) := DegreeCode.encode κ k hk

def firstKey : Key (U₀) none cn k :=
  ⟨.inl none,congrArg VariablePacketCut.Cell.head (root_state (U₀) none cn k cf)⟩

theorem firstKey_of_cut_path {z : Option (complete A).Points ⊕ OrdinaryBlocks.Tag (augmentGraph A)}
    (h : Relation.ReflTransGen (cutBelow (U₀) none cn k).R (.inl none) z) :
    VariableSourceFrame.key (U₀) none cn k z = firstKey A (k:=k) := by
  apply (key_eq_cell (U₀) none cn k).mpr
  apply (true_cone_of_key (U₀) none cn k (firstKey A (k:=k)).property).mpr
  rw [show (firstKey A (k:=k)).val = .inl none from rfl,root_state (U₀) none cn k cf]
  exact h

theorem contextual_readback :
    ∃ c : (M₀).FirstContext (startCode k hkC),
      (M₀).contextPoint _ c = (Q₀).point A.parent ∧
      (M₀).contextTag _ c = (Q₀).tag A.first := by
  let i : (D₀).Index := firstKey A (k:=k)
  have hs : (D₀).up i = none :=
    (coded_start_iff (U₀) none cn k cf Rb Lc hm hkI hkC i).mpr rfl
  have hP := root_path_in_start A hm hM ((hkI).trans hk.le) hC
  have hp := firstKey_of_cut_path A hP.1
  have ht := firstKey_of_cut_path A hP.2
  have hK : ((A₀).addr i).tip.q = startCode k hkC := by
    apply DegreeCode.value_injective
    exact (coded_start_value (U₀) none cn k cf Rb Lc hm hkI hkC i hs).trans
      (DegreeCode.value_encode κ k hkC).symm
  apply (M₀).context_for _ ((A₀).addr_start i hs) hK ((Q₀).point A.parent) ((Q₀).tag A.first) ?_ ?_
  · change (A₀).addr (VariableSourceFrame.key (U₀) none cn k (.inl ((rootedImage A).point A.parent))) =
      (A₀).addr i
    exact congrArg (A₀).addr hp
  · change (A₀).addr (VariableSourceFrame.key (U₀) none cn k (.inr ((rootedImage A).tag A.first))) =
      (A₀).addr i
    exact congrArg (A₀).addr ht

#print axioms contextual_readback
end
end IU.Root.BlockIncidence.WholeStar.CompleteBody
