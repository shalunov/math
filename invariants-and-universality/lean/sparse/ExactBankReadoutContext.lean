module
public import PacketSystemComponentMapExact
public import BankContextCaptureExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenReceiver.Bank
open PacketGraft MenuGraft MenuNormalization IU.ValencyUpper OrdinaryBlocks CountablePackets
open PacketCut PacketJoin MenuCut ConeCoding OpenMenu
open WholeStar
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}} (M : Bank P κ m)
local notation "H₀" => M.frame.gluedSystem

def PaletteBounded (P : Palette.{u}) (m : Cardinal.{u}) : Prop :=
  ∀ (V : Type u) (K : SimpleGraph V), P.allowed V K → Cardinal.mk V ≤ m

theorem palette_packet_size (hP : PaletteBounded P m) (A : Packet P κ m b) (t : A.tags) :
    Cardinal.mk (A.sys.members t) ≤ m := by
  rw [A.clears]
  exact hP _ _ (A.palette t)

theorem allWhole (t : Graft.Tags (B:=M.localB)) : Nonseparable ((H₀).piece t) :=
  InternalSparse.SplitCompletion.nonseparable_map _ (t.1.tip.Local.whole t.2)

theorem allClear (t : Graft.Tags (B:=M.localB)) : (H₀).members t = ((H₀).piece t).support := by
  change M.frame.pointIn t.1 '' (t.1.tip.Local.sys.members t.2) =
    ((t.1.tip.Local.sys.piece t.2).map (M.frame.pointIn t.1)).support
  let j : t.1.tip.Local.tags := t.2
  exact (congrArg (Set.image (M.frame.pointIn t.1)) (t.1.tip.Local.clears j)).trans
    (SimpleGraph.support_map _ _).symm

theorem fullLaws (hm : 2 ≤ m) : ConeCoding.Laws (H₀) P κ m where
  whole := allWhole M
  clears := allClear M
  valency_lt := M.receiver_cap
  legal := fun t => (M.assembled_shape hm) _ (InternalSparse.nonseparable_piece_maximal (H₀)
    M.receiver_no_cycle t (allWhole M t))

structure RootBlock where
  r : M.frame.Points
  tag : Graft.Tags (B:=M.localB)
  mem : r ∈ (H₀).members tag

theorem rootBlock_ext {x y : RootBlock M} (hr : x.r = y.r) (ht : x.tag = y.tag) : x = y := by
  cases x
  cases y
  congr

namespace RootBlock
open SystemComponent
variable (I : RootBlock M)
abbrev receiver := system (H₀) I.r
def readRoot : Inside (H₀) I.r := ⟨I.r,rfl⟩
def readTag : LocalTag (H₀) I.r :=
  localTag (H₀) I.r (allWhole M) (allClear M) rfl I.mem

theorem incidenceConn : (receiver M I).incidence.Preconnected :=
  SystemComponent.connected (H₀) I.r (allWhole M) (allClear M)

theorem incidenceFree : CycleFree (receiver M I).incidence :=
  SystemComponent.acyclic (H₀) I.r M.receiver_no_cycle

theorem laws (h₂ : 2 ≤ m) : Laws (receiver M I) P κ m :=
  SystemComponent.laws (H₀) I.r (allWhole M) (allClear M) (fullLaws M h₂)

theorem readForward : (FullOrientation (receiver M I) (readRoot M I) (incidenceConn M I)).R
    (.inl (readRoot M I)) (.inr (readTag M I)) := by
  have hm : readRoot M I ∈ (receiver M I).members (readTag M I) := I.mem
  rcases full_root_edge_direction (receiver M I).incidence (.inl (readRoot M I)) (incidenceConn M I)
    (incidenceFree M I) ((receiver M I).pointPiece hm) with h|h
  · exact h
  · exact (VariableSourcePacket.root_no_predecessor (receiver M I) (readRoot M I) (incidenceConn M I)
      (incidenceFree M I) ⟨_,h⟩).elim

def receive (h₂ : 2 ≤ m) (hP : PaletteBounded P m) (hm : m < b) (hb : ℵ₀ ≤ b) :
    Packet P κ m b := by
  let R := receiver M I
  let i := readTag M I
  let L := laws M I h₂
  have hSize : Cardinal.mk (R.members i) ≤ m := by
    rw [L.clears]
    exact hP _ _ (L.legal i).1
  have hD : valency (R.piece i) (readRoot M I) ≤ m :=
    (Cardinal.mk_le_mk_of_subset (fun _ h => (R.supported h).2)).trans hSize
  exact actualPacket R (readRoot M I) (incidenceConn M I) b i (readRoot M I)
    (readForward M I) (incidenceFree M I) L hm hb (hSize.trans hm.le) (hD.trans_lt hm)

end RootBlock

abbrev GoodFirstContext (d : DegreeCode κ) :=
  {c : M.FirstContext d // M.contextPoint d c ∈ (H₀).members (M.contextTag d c)}

def fromContext (d : DegreeCode κ) (c : GoodFirstContext M d) : RootBlock M :=
  ⟨M.contextPoint d c.val,M.contextTag d c.val,c.property⟩

def receiveList (d : DegreeCode κ) (h₂ : 2 ≤ m) (hP : PaletteBounded P m) (hm : m < b) (hb : ℵ₀ ≤ b) :
    Set (Packet P κ m b) :=
  Set.range (fun c : GoodFirstContext M d => RootBlock.receive M (fromContext M d c) h₂ hP hm hb)

theorem receiveList_size (d : DegreeCode κ) (h₂ : 2 ≤ m) (hP : PaletteBounded P m) (hm : m < b)
    (hb : ℵ₀ ≤ b) (hd : ℵ₀ ≤ d.value) :
    Cardinal.mk (receiveList M d h₂ hP hm hb) ≤ d.value :=
  Cardinal.mk_range_le.trans ((Cardinal.mk_subtype_le _).trans (M.firstContextSize d hd))

#print axioms receiveList_size
end
end IU.Root.BlockIncidence.OpenReceiver.Bank
