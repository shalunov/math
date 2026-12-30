import IU13BNativeGStarPhaseA
import IU13BNativeRule5MountRowsPacket
import IU13BNativeRule5MountBranch
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.RankClock
open IU13B2.Dyadic.InternalTree.Loom IU13B1.NativeProjection
namespace IU13B1.NativeGstar.Rule5Mount
variable {V : ZFCModel.{0}}

/-- All fields of the nominal game are preserved. The two structures
use different Lean type names, so the conversions are explicit. -/
def native (b : Rule5.GStarAtoms V) : GStarAtoms V :=
  ⟨b.X,b.types,b.arity,b.domain,b.elastic,b.root,b.exceeds,b.subtype,b.high,b.cap,b.node⟩

def localAtoms (b : GStarAtoms V) : Rule5.GStarAtoms V :=
  ⟨b.X,b.types,b.arity,b.domain,b.elastic,b.root,b.exceeds,b.subtype,b.high,b.cap,b.node⟩

theorem native_local (b : GStarAtoms V) : native (localAtoms b) = b := rfl
theorem local_native (b : Rule5.GStarAtoms V) : localAtoms (native b) = b := rfl

structure Book (V : ZFCModel.{0}) where
  H : V.obj
  Y : V.obj
  Length : V.obj
  Tape : V.obj
  PrevT : V.obj
  LensT : V.obj
  WordsT : V.obj
  SubtypesT : V.obj
  InputsT : V.obj
  WordStock : V.obj
  Prev : V.obj
  Lens : V.obj
  Words : V.obj
  Subtypes : V.obj
  Inputs : V.obj
  Moves : V.obj
  Packets : V.obj
  Ranked : V.obj
  A : V.obj

structure Mounted (V : ZFCModel.{0}) (b : GStarAtoms V) (Payload Marks rankX : V.obj)
    (d : Book V) : Prop where
  histories : ∀ p, V.mem p d.H ↔ ∃ n h, V.mem n V.omega ∧ V.Map h n d.Packets ∧ p = V.ordered n h
  len : V.Map d.Length d.H V.omega
  tape : V.Map d.Tape d.H d.Y
  decode : ∀ p, V.mem p d.H → V.Map (V.app d.Tape p) (V.app d.Length p) d.Packets ∧
    p = V.ordered (V.app d.Length p) (V.app d.Tape p)
  prev : V.Map d.Prev d.H d.PrevT
  lens : V.Map d.Lens d.H d.LensT
  words : V.Map d.Words d.H d.WordsT
  subtypes : V.Map d.Subtypes d.H d.SubtypesT
  inputs : V.Map d.Inputs d.H d.InputsT
  reads : ∀ h, V.mem h d.H →
    let n := V.app d.Length h
    V.Map (V.app d.Lens h) n V.omega ∧ V.Map (V.app d.Words h) n d.WordStock ∧
    V.Map (V.app d.Subtypes h) n b.types ∧ V.Map (V.app d.Inputs h) n b.X ∧
    (n = V.empty → V.app d.Prev h = V.empty) ∧
    (n ≠ V.empty → V.mem (V.app d.Prev h) b.types) ∧
    (∀ j, V.mem j n → V.Map (V.app (V.app d.Words h) j) (V.app (V.app d.Lens h) j) V.omega) ∧
    ∀ j, V.mem j n → ∀ r : GStarRound V, V.app (V.app d.Tape h) j = packet r →
      V.app (V.app d.Lens h) j = r.k ∧ V.app (V.app d.Words h) j = r.t ∧
      V.app (V.app d.Subtypes h) j = r.w ∧ V.app (V.app d.Inputs h) j = r.x ∧
      (n = V.succ j → V.app d.Prev h = r.u)
  moves : Rule5.HistoryMoves V b.types d.Moves
  packets : Rule5.HistoryPackets V b.types b.X d.Packets
  ranked : V.Rel d.H d.Packets d.Ranked (Rule5.HistoryPacketAt V d.Length d.Inputs b.X)
  phase : V.Rel d.H d.Moves d.A (CodedHistoryII V V.omega V.empty b.X b.types b.arity
    b.domain b.elastic b.root b.exceeds Payload Marks d.Ranked
    d.Length d.Prev d.Lens d.Words d.Subtypes d.Inputs rankX)
  rows : ∀ h, V.mem h d.H →
    OriginalIIRowRead V b h d.Moves d.A d.Ranked d.Length rankX (V.app d.Prev h)
      (V.app d.Lens h) (V.app d.Words h) (V.app d.Subtypes h) (V.app d.Inputs h)

/-- The actual Phase A theorem produces a single graph for every history.
No table, packet membership or history length is postulated. -/
theorem actual_book (b : GStarAtoms V) {Payload Marks Codes : V.obj} (rankX : V.obj)
    (pm : V.Map Payload b.types (V.power Codes))
    (auth : ∀ u s t, b.node u s t ↔ ActualPayloadNode V Payload Marks u s t) :
    ∃ d, Mounted V b Payload Marks rankX d := by
  obtain ⟨Moves,mv⟩ := Rule5.original_history_moves V b.types
  obtain ⟨P,ps⟩ := Rule5.original_history_packets V b.types b.X
  obtain ⟨H,Y,L,W,hist,lm,wm,decode⟩ := gstar_history_rows V P
  obtain ⟨PrevT,LensT,WordsT,SubtypesT,InputsT,WordStock,Prev,Lens,Words,Subtypes,Inputs,
    prev,lens,words,subtypes,inputs,reads⟩ :=
    packet_history_rows lm wm (fun _ h => (decode _ h).1) ps
  obtain ⟨Ranked,rk⟩ := V.relate H P (push L (push Inputs (V.env b.X)))
    (fun q => Rule5.HistoryPacketAt V (q 2) (q 3) (q 4) (q 0) (q 1))
    (by unfold Rule5.HistoryPacketAt Rule5.RoundFields; sets16410)
  obtain ⟨A,phase,rows⟩ := actual_original_phase_A b (Moves:=Moves) (Ranked:=Ranked)
    (rankX:=rankX) pm auth lm prev lens words subtypes inputs
  exact ⟨⟨H,Y,L,W,PrevT,LensT,WordsT,SubtypesT,InputsT,WordStock,Prev,Lens,Words,Subtypes,
    Inputs,Moves,P,Ranked,A⟩,hist,lm,wm,decode,prev,lens,words,subtypes,inputs,reads,mv,ps,rk,
    phase,rows⟩

private theorem rel_unique {X Y R S : V.obj} {P : V.obj → V.obj → Prop}
    (r : V.Rel X Y R P) (s : V.Rel X Y S P) : R = S := by
  apply V.laws.ext
  intro p
  constructor
  · intro hp
    obtain ⟨x,y,hx,hy,rfl⟩ := r.1 _ hp
    exact (s.2 _ _ hx hy).mpr ((r.2 _ _ hx hy).mp hp)
  · intro hp
    obtain ⟨x,y,hx,hy,rfl⟩ := s.1 _ hp
    exact (r.2 _ _ hx hy).mpr ((s.2 _ _ hx hy).mp hp)

variable {b : GStarAtoms V} {Payload Marks rankX : V.obj} {d : Book V}

/-- Uniqueness holds on the entire internal stock, before specializing
to a token. In the last step CodedHistoryII reduces to the very same
predicate in the two namespaces. -/
theorem Mounted.identify (m : Mounted V b Payload Marks rankX d)
    {Moves Packets Ranked A : V.obj}
    (moves : Rule5.HistoryMoves V b.types Moves)
    (packets : Rule5.HistoryPackets V b.types b.X Packets)
    (ranked : V.Rel d.H Packets Ranked (Rule5.HistoryPacketAt V d.Length d.Inputs b.X))
    (phase : V.Rel d.H Moves A (Rule5.CodedHistoryII V V.omega V.empty b.X b.types b.arity
      b.domain b.elastic b.root b.exceeds Payload Marks Ranked
      d.Length d.Prev d.Lens d.Words d.Subtypes d.Inputs rankX)) :
    Moves = d.Moves ∧ Packets = d.Packets ∧ Ranked = d.Ranked ∧ A = d.A := by
  have me := V.laws.ext Moves d.Moves (fun p => (moves p).trans (m.moves p).symm)
  have pe := V.laws.ext Packets d.Packets (fun p => (packets p).trans (m.packets p).symm)
  subst Moves Packets
  have re := rel_unique ranked m.ranked
  subst Ranked
  exact ⟨rfl,rfl,rfl,rel_unique phase m.phase⟩

end IU13B1.NativeGstar.Rule5Mount
