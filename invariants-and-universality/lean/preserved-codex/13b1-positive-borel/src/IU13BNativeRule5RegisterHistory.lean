import IU13BNativeRule5TypedPhase

/- The typed phase-I and raw slots in RoundFields are still open at
the moment II names its triple. Construct all their typed completions.
The history, its length map and its raw input register are kept fixed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel

namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

theorem history_finite_words (V : ZFCModel.{0}) (X : V.obj) :
    ∃ W, ∀ t, V.mem t W ↔ ∃ k, V.mem k V.omega ∧ V.Map t k X := by
  obtain ⟨P,p⟩ := V.cartesian V.omega X
  obtain ⟨W,w⟩ := V.cut (V.power P) (push V.omega (V.env X))
    (fun s => ∃ k, V.mem k (s 1) ∧ V.Map (s 0) k (s 2)) (by sets16410)
  change ∀ t, V.mem t W ↔ V.mem t (V.power P) ∧
    ∃ k, V.mem k V.omega ∧ V.Map t k X at w
  refine ⟨W,fun t => (w _).trans ⟨And.right,?_⟩⟩
  rintro ⟨k,kw,m⟩
  refine ⟨(V.laws.power_spec _ _).mpr ?_,k,kw,m⟩
  intro z zt
  obtain ⟨i,ik,rfl⟩ := m.1 _ zt
  exact (p _).mpr ⟨i,_,V.omega_ord.1 _ kw _ ik,(m.2 _ ik).1,rfl⟩

/-- The original move alphabet consists of a natural pointer, an
internally finite natural word and a token. -/
def HistoryMoves (V : ZFCModel.{0}) (Types Moves : V.obj) : Prop :=
  ∀ y, V.mem y Moves ↔ ∃ l k t u, y = IITriple V l t u ∧ V.mem l V.omega ∧
    V.mem k V.omega ∧ V.Map t k V.omega ∧ V.mem u Types

theorem original_history_moves (V : ZFCModel.{0}) (Types : V.obj) :
    ∃ Moves, HistoryMoves V Types Moves := by
  obtain ⟨W,w⟩ := history_finite_words V V.omega
  obtain ⟨P,p⟩ := V.cartesian W Types
  obtain ⟨Moves,m⟩ := V.cartesian V.omega P
  refine ⟨Moves,fun y => (m _).trans ⟨?_,?_⟩⟩
  · rintro ⟨l,z,lw,zp,rfl⟩
    obtain ⟨t,u,tw,ut,rfl⟩ := (p _).mp zp
    obtain ⟨k,kw,tm⟩ := (w _).mp tw
    exact ⟨l,k,t,u,rfl,lw,kw,tm,ut⟩
  · rintro ⟨l,k,t,u,rfl,lw,kw,tm,ut⟩
    exact ⟨l,_,lw,(p _).mpr ⟨t,u,(w _).mpr ⟨k,kw,tm⟩,ut,rfl⟩,rfl⟩

def HistoryPackets (V : ZFCModel.{0}) (Types X P : V.obj) : Prop :=
  ∀ p, V.mem p P ↔ ∃ r : GStarRound V, p = packet r ∧
    V.mem r.n V.omega ∧ V.mem r.l V.omega ∧ V.mem r.k V.omega ∧
    V.Map r.t r.k V.omega ∧ V.mem r.u Types ∧ V.mem r.w Types ∧
    V.mem r.x X ∧ V.Map r.s r.k X

/-- The packet set has the eight actual fields in the original order.
A type declaration and a later raw replacement remain independent. -/
theorem original_history_packets (V : ZFCModel.{0}) (Types X : V.obj) :
    ∃ P, HistoryPackets V Types X P := by
  obtain ⟨W,w⟩ := history_finite_words V V.omega
  obtain ⟨S,s⟩ := history_finite_words V X
  obtain ⟨a,pa⟩ := V.cartesian X S
  obtain ⟨b,pb⟩ := V.cartesian Types a
  obtain ⟨c,pc⟩ := V.cartesian Types b
  obtain ⟨d,pd⟩ := V.cartesian W c
  obtain ⟨e,pe⟩ := V.cartesian V.omega d
  obtain ⟨f,pf⟩ := V.cartesian V.omega e
  obtain ⟨g,pg⟩ := V.cartesian V.omega f
  obtain ⟨P,read⟩ := V.cut g (push V.omega (push Types (V.env X)))
    (fun q => ∃ n l k t u w x s, RoundFields V (q 0) n l k t u w x s ∧
      V.mem n (q 1) ∧ V.mem l (q 1) ∧ V.mem k (q 1) ∧
      V.Map t k (q 1) ∧ V.mem u (q 2) ∧ V.mem w (q 2) ∧
      V.mem x (q 3) ∧ V.Map s k (q 3)) (by unfold RoundFields; sets16410)
  refine ⟨P,fun p => (read _).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,n,l,k,t,u,w,x,s,h,rest⟩
    let r : GStarRound V := ⟨n,l,k,t,u,w,x,s⟩
    exact ⟨r,(packet_fields r p).mp h,rest⟩
  · rintro ⟨r,rfl,nw,lw,kw,tm,ut,wt,xx,sm⟩
    have ha := (pa _).mpr ⟨r.x,r.s,xx,(s _).mpr ⟨r.k,kw,sm⟩,rfl⟩
    have hb := (pb _).mpr ⟨r.w,_,wt,ha,rfl⟩
    have hc := (pc _).mpr ⟨r.u,_,ut,hb,rfl⟩
    have hd := (pd _).mpr ⟨r.t,_,(w _).mpr ⟨r.k,kw,tm⟩,hc,rfl⟩
    have he := (pe _).mpr ⟨r.k,_,kw,hd,rfl⟩
    have hf := (pf _).mpr ⟨r.l,_,lw,he,rfl⟩
    exact ⟨(pg _).mpr ⟨r.n,_,nw,hf,rfl⟩,r.n,r.l,r.k,r.t,r.u,r.w,r.x,r.s,
      (packet_fields r _).mpr rfl,nw,lw,kw,tm,ut,wt,xx,sm⟩

/-- Only packets whose clock and visible input prefix agree with
the two actual registers of this history enter its candidate relation. -/
def HistoryPacketAt (V : ZFCModel.{0}) (Length Inputs X hist pkt : V.obj) : Prop :=
  ∃ n l k t u w x s xs, RoundFields V pkt n l k t u w x s ∧
    V.atPair Length hist n ∧ V.atPair Inputs hist xs ∧ V.Map xs n X ∧ V.sub s xs

theorem original_history_registers (V : ZFCModel.{0}) (H Length Inputs Types X : V.obj) :
    ∃ Moves P Ranked, HistoryMoves V Types Moves ∧ HistoryPackets V Types X P ∧
      V.Rel H P Ranked (HistoryPacketAt V Length Inputs X) := by
  obtain ⟨Moves,m⟩ := original_history_moves V Types
  obtain ⟨P,p⟩ := original_history_packets V Types X
  obtain ⟨Ranked,r⟩ := V.relate H P (push Length (push Inputs (V.env X)))
    (fun q => HistoryPacketAt V (q 2) (q 3) (q 4) (q 0) (q 1))
    (by unfold HistoryPacketAt RoundFields; sets16410)
  exact ⟨Moves,P,Ranked,m,p,r⟩

theorem history_register_read
    {H Length Inputs Types X Moves P Ranked hist n l k t u w x s xs : V.obj}
    (m : HistoryMoves V Types Moves) (p : HistoryPackets V Types X P)
    (r : V.Rel H P Ranked (HistoryPacketAt V Length Inputs X))
    (hh : V.mem hist H) (ln : V.atPair Length hist n) (xr : V.atPair Inputs hist xs)
    (nw : V.mem n V.omega) (lw : V.mem l V.omega) (kw : V.mem k V.omega)
    (tm : V.Map t k V.omega) (xm : V.Map xs n X) (ss : V.Map s k X)
    (sread : V.sub s xs) (ut : V.mem u Types) (wt : V.mem w Types) (xx : V.mem x X) :
    V.mem (IITriple V l t u) Moves ∧
      ∃ pkt, V.atPair Ranked hist pkt ∧ RoundFields V pkt n l k t u w x s := by
  let row : GStarRound V := ⟨n,l,k,t,u,w,x,s⟩
  have pkt := (p (packet row)).mpr ⟨row,rfl,nw,lw,kw,tm,ut,wt,xx,ss⟩
  have fields := (packet_fields row (packet row)).mpr rfl
  exact ⟨(m _).mpr ⟨l,k,t,u,rfl,lw,kw,tm,ut⟩,packet row,
    (r.2 _ _ hh pkt).mpr ⟨n,l,k,t,u,w,x,s,xs,fields,ln,xr,xm,sread⟩,fields⟩

theorem nonroot_register_read
    {H Length Inputs Types X Moves P Ranked hist n l k t u s xs lens i : V.obj}
    (m : HistoryMoves V Types Moves) (p : HistoryPackets V Types X P)
    (r : V.Rel H P Ranked (HistoryPacketAt V Length Inputs X))
    (hh : V.mem hist H) (ln : V.atPair Length hist n) (xr : V.atPair Inputs hist xs)
    (nw : V.mem n V.omega) (lm : V.Map lens n V.omega) (len : V.atPair lens l i)
    (step : k = V.succ i) (tm : V.Map t k V.omega) (xm : V.Map xs n X)
    (ss : V.Map s k X) (sread : V.sub s xs) (ut : V.mem u Types) :
    V.mem (IITriple V l t u) Moves ∧
      ∃ pkt w x, V.atPair Ranked hist pkt ∧ RoundFields V pkt n l k t u w x s := by
  obtain ⟨ll,iw⟩ := pair_domain lm len
  have kw : V.mem k V.omega := step.symm ▸ V.laws.infinity.1.2 _ iw
  obtain ⟨stock,pkt,rd,fields⟩ := history_register_read m p r hh ln xr nw
    (V.omega_ord.1 _ nw _ ll) kw tm xm ss sread ut ut (xm.2 _ ll).1
  exact ⟨stock,pkt,u,V.app xs l,rd,fields⟩

theorem root_register_read
    {H Length Inputs Types X Moves P Ranked hist n u xs x : V.obj}
    (m : HistoryMoves V Types Moves) (p : HistoryPackets V Types X P)
    (r : V.Rel H P Ranked (HistoryPacketAt V Length Inputs X))
    (hh : V.mem hist H) (ln : V.atPair Length hist n) (xr : V.atPair Inputs hist xs)
    (nw : V.mem n V.omega) (xm : V.Map xs n X) (xx : V.mem x X) (ut : V.mem u Types) :
    V.mem (IITriple V V.empty V.empty u) Moves ∧
      ∃ pkt w x, V.atPair Ranked hist pkt ∧
        RoundFields V pkt n V.empty V.empty V.empty u w x V.empty := by
  have emp (Y : V.obj) : V.Map V.empty V.empty Y :=
    ⟨fun _ h => (V.laws.empty_spec _ h).elim,fun _ h => (V.laws.empty_spec _ h).elim⟩
  obtain ⟨stock,pkt,rd,fields⟩ := history_register_read m p r hh ln xr nw
    V.laws.infinity.1.1 V.laws.infinity.1.1 (emp V.omega) xm (emp X)
    (fun _ h => (V.laws.empty_spec _ h).elim) ut ut xx
  exact ⟨stock,pkt,u,x,rd,fields⟩

end IU13B1.RankClock.Rule5
