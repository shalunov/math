import IU13BNativeRule5MountAppend
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.RankClock
open IU13B2.Dyadic.InternalTree.Loom IU13B1.NativeProjection
namespace IU13B1.NativeGstar.Rule5Mount
variable {V : ZFCModel.{0}}

variable {b : GStarAtoms V} {d : Book V}
variable {δ W θ Tower Tree T Clock K Sats νL x y Codes Free Largest Inside Inacc Stretch Payload
  Marks Lang Raw Names F PP Par Var EncName namedδ rankX Bound Pairs Real : V.obj}

/-- Raw replacement, append and the chooser's index set share the same
carrier with the phase graph. -/
structure RawTables (V : ZFCModel.{0}) (b : GStarAtoms V) (d : Book V)
    (J Z Kraw append raw : V.obj) : Prop where
  keys : V.Product d.H d.Moves J
  posts : V.Product d.H d.Packets Z
  pairs : V.Product Z b.X Kraw
  appendMap : V.Map append Z d.H
  appendRel : V.Rel Z d.H append (AppendPacket V d.Length d.Tape)
  appendRead : ∀ h a, V.mem h d.H → V.mem a d.Packets →
    let q := V.app append (V.ordered h a)
    V.app d.Length q = V.succ (V.app d.Length h) ∧
    V.sub (V.app d.Tape h) (V.app d.Tape q) ∧ V.app (V.app d.Tape q) (V.app d.Length h) = a
  action : V.Map raw Kraw d.H
  rawRel : V.Rel Kraw d.H raw (RawRoundEdge V append)
  rawRead : ∀ h (r : GStarRound V) x, V.mem h d.H → V.mem (V.ordered h (packet r)) Z →
    V.mem x b.X → V.mem (packet (withRaw r x)) d.Packets →
    V.app raw (V.ordered (V.ordered h (packet r)) x) =
      V.app append (V.ordered h (packet (withRaw r x)))

theorem Mounted.replace (m : Mounted V b Payload Marks rankX d)
    {r : GStarRound V} {x : V.obj} (p : V.mem (packet r) d.Packets) (hx : V.mem x b.X) :
    V.mem (packet (withRaw r x)) d.Packets := by
  obtain ⟨a,e,rn,rl,rk,rt,ru,rw,_,rs⟩ := (history_packet_nominal m.packets _).mp p
  have eq := packet_inj e
  subst a
  exact (history_packet_nominal m.packets _).mpr ⟨_,rfl,rn,rl,rk,rt,ru,rw,hx,rs⟩

theorem Mounted.raw_tables (m : Mounted V b Payload Marks rankX d) :
    ∃ J Z Kraw append raw, RawTables V b d J Z Kraw append raw := by
  obtain ⟨J,jp⟩ := V.cartesian d.H d.Moves
  obtain ⟨Z,append,zp,am,ar,read⟩ := append_on_book m.histories m.len m.tape m.decode
  obtain ⟨Kraw,raw,kp,rr,rm,rd⟩ :=
    actual_literal_raw_round_edge (X:=b.X) (Z:=Z) zp am (by
      intro z hz
      obtain ⟨h,p,hh,hp,rfl⟩ := (zp _).mp hz
      obtain ⟨r,e,_⟩ := (history_packet_nominal m.packets _).mp hp
      subst p
      exact ⟨h,hh,r,rfl,fun _ hx => m.replace hp hx⟩)
  exact ⟨J,Z,Kraw,append,raw,jp,zp,kp,am,ar,read,rm,rr,rd⟩

end IU13B1.NativeGstar.Rule5Mount
