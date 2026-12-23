module
public import BoundedBodyAdmissionExact
public import BankFirstContextExact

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
local notation "hkI" => hM.trans hm.le
local notation "hkC" => hk.trans hb
local notation "ρ" => rename (U₀) none cn k cf Rb Lc hm hkI hkC
local notation "ρG" => glues (U₀) none cn k cf Rb Lc hm hkI hkC
local notation "Σ₀" => exactSource (U₀) none cn k cf Rb Lc hm hkI hkC
variable (a : MenuTheorem.ProductAt P κ m k)
local notation "M₀" => BridgePacket.fromMenuProduct (sourceTwoLe hM) hm hkI hkC a
variable (hFit : ∀ (d : BridgePacket.Tail κ k), d.val.value < b →
    sourceMenus A hM hm hk hb hC d ≤ a d)
local notation "A₀" => admitted A hM hm hk hb hC a hFit

def sourceSystemMap : (U₀).Map (D₀).graft.gluedSystem :=
  Packet.mapComp (VariableSourceFrame.systemMap (U₀) none cn k cf) ((ρ).systemMap ρG)

theorem sourceSystemMap_onto : OntoMembers (sourceSystemMap A hM hm hk hb hC) :=
  Packet.mapComp_onto _ _ (VariableSourceFrame.source_whole_members (U₀) none cn k cf) ((ρ).onto ρG)

theorem sourceSystemMap_iso (x : Option (complete A).Points) :
    (sourceSystemMap A hM hm hk hb hC).point x = (Σ₀) x := rfl

def allSourceMap : (U₀).Map (M₀).frame.gluedSystem :=
  Packet.mapComp (sourceSystemMap A hM hm hk hb hC) (A₀).map

theorem allSourceMap_onto : OntoMembers (allSourceMap A hM hm hk hb hC a hFit) :=
  Packet.mapComp_onto _ _ (sourceSystemMap_onto A hM hm hk hb hC) (A₀).onto_map

def fullPacketMap : A.sys.Map (M₀).frame.gluedSystem :=
  Packet.mapComp (rootedImage A) (allSourceMap A hM hm hk hb hC a hFit)

theorem fullPacketMap_onto : OntoMembers (fullPacketMap A hM hm hk hb hC a hFit) :=
  Packet.mapComp_onto _ _ (rootedImage_onto A) (allSourceMap_onto A hM hm hk hb hC a hFit)

theorem source_owned (x : Option (complete A).Points) (hn : x ≠ none) :
    let z := (sourceSystemMap A hM hm hk hb hC).point x
    z.2.val ≠ ((D₀).pkt z.1).parent ∧
    valency (D₀).graft.gluedSystem.graph z = ((D₀).pkt z.1).wanted z.2.val := by
  let z := (sourceSystemMap A hM hm hk hb hC).point x
  have hZ : ¬ (D₀).removed z :=
    fun h => hn ((source_removed_iff (U₀) none cn k cf Rb Lc hm hkI hkC x).mp h)
  exact ⟨retained_not_local_parent (U₀) none cn k cf Rb Lc hm hkI hkC z hZ,
    actual_graft_degree (U₀) none cn k cf Rb Lc hm hkI hkC z hZ⟩

theorem allSourceMap_degree {x : Option (complete A).Points} (hn : x ≠ none) :
    valency (U₀).graph x = valency (M₀).frame.gluedSystem.graph ((allSourceMap A hM hm hk hb hC a hFit).point x) := by
  have h := source_owned A hM hm hk hb hC x hn
  exact (valency_iso (Σ₀) x).trans ((A₀).exact_owned_degree _ h.1 h.2)

theorem allSourceMap_star {x : Option (complete A).Points} (hn : x ≠ none)
    (hX : valency (U₀).graph x ≤ m) :
    FillsStar (U₀).graph (M₀).frame.gluedSystem.graph (allSourceMap A hM hm hk hb hC a hFit).point x := by
  have ho := source_owned A hM hm hk hb hC x hn
  have hs := PacketTheorem.iso_whole_star (Σ₀) x
  have ht := (A₀).fills_owned_star _ ho.1 ((ho.2.symm.trans (valency_iso (Σ₀) x).symm).trans_le hX)
  unfold FillsStar at hs ht ⊢
  exact (Set.image_image (A₀).map.point (Σ₀) _).symm.trans
    ((congrArg (Set.image (A₀).map.point) hs).trans ht)

theorem fullPacketMap_degree {x : A.points} (hx : x ≠ A.parent) :
    valency (M₀).frame.gluedSystem.graph ((fullPacketMap A hM hm hk hb hC a hFit).point x) = A.wanted x := by
  have hn : (rootedImage A).point x ≠ none := by rw [rootedImage_points]; exact Option.some_ne_none _
  exact (allSourceMap_degree A hM hm hk hb hC a hFit hn).symm.trans
    (rootedImage_degree A (hM.trans (hm.le.trans hk.le)) hx)

theorem fullPacketMap_star {x : A.points} (hx : x ≠ A.parent) (hD : A.wanted x ≤ m) :
    FillsStar A.sys.graph (M₀).frame.gluedSystem.graph (fullPacketMap A hM hm hk hb hC a hFit).point x := by
  have hs := rootedImage_fills A (hm.trans hk) hx hD
  have hn : (rootedImage A).point x ≠ none := by rw [rootedImage_points]; exact Option.some_ne_none _
  have ht := allSourceMap_star A hM hm hk hb hC a hFit hn
    ((rootedImage_degree A (hM.trans (hm.le.trans hk.le)) hx).trans_le hD)
  unfold FillsStar at hs ht ⊢
  exact (Set.image_image (allSourceMap A hM hm hk hb hC a hFit).point (rootedImage A).point _).symm.trans
    ((congrArg (Set.image (allSourceMap A hM hm hk hb hC a hFit).point) hs).trans ht)

#print axioms fullPacketMap_onto
#print axioms fullPacketMap_degree
#print axioms fullPacketMap_star
end
end IU.Root.BlockIncidence.WholeStar.CompleteBody
