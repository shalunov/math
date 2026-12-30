import IU13BNativeRule5MountRows
import IU13BNativeRule5PacketWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.NativeGstar
variable {V : ZFCModel.{0}} {H L W Y A Types X : V.obj}

/-- Read the packet stock as original Loom rounds, with the same eight
fields. In particular the word domain is exactly the stored length. -/
theorem history_packet_nominal (packets : RankClock.Rule5.HistoryPackets V Types X A)
    (p : V.obj) :
    V.mem p A ↔ ∃ r : GStarRound V, p = packet r ∧
      V.mem r.n V.omega ∧ V.mem r.l V.omega ∧ V.mem r.k V.omega ∧
      V.Map r.t r.k V.omega ∧ V.mem r.u Types ∧ V.mem r.w Types ∧
      V.mem r.x X ∧ V.Map r.s r.k X := by
  refine (packets _).trans ⟨?_,?_⟩
  · rintro ⟨r,e,rd⟩
    exact ⟨⟨r.n,r.l,r.k,r.t,r.u,r.w,r.x,r.s⟩,e,rd⟩
  rintro ⟨r,e,rd⟩
  exact ⟨⟨r.n,r.l,r.k,r.t,r.u,r.w,r.x,r.s⟩,e,rd⟩

/-- All five history tables are fixed on H before a particular history
is chosen. The earlier subtype comes from the field w, while the latest
II input comes from u at the immediate predecessor of the length. -/
theorem packet_history_rows
    (lm : V.Map L H V.omega) (wm : V.Map W H Y)
    (stock : ∀ h, V.mem h H → V.Map (V.app W h) (V.app L h) A)
    (packets : RankClock.Rule5.HistoryPackets V Types X A) :
    ∃ PrevT LensT WordsT SubtypesT InputsT WordStock Prev Lens Words Subtypes Inputs,
      V.Map Prev H PrevT ∧ V.Map Lens H LensT ∧ V.Map Words H WordsT ∧
      V.Map Subtypes H SubtypesT ∧ V.Map Inputs H InputsT ∧
      ∀ h, V.mem h H →
        let n := V.app L h
        V.Map (V.app Lens h) n V.omega ∧ V.Map (V.app Words h) n WordStock ∧
        V.Map (V.app Subtypes h) n Types ∧ V.Map (V.app Inputs h) n X ∧
        (n = V.empty → V.app Prev h = V.empty) ∧
        (n ≠ V.empty → V.mem (V.app Prev h) Types) ∧
        (∀ j, V.mem j n → V.Map (V.app (V.app Words h) j) (V.app (V.app Lens h) j) V.omega) ∧
        ∀ j, V.mem j n → ∀ r : GStarRound V, V.app (V.app W h) j = packet r →
          V.app (V.app Lens h) j = r.k ∧ V.app (V.app Words h) j = r.t ∧
          V.app (V.app Subtypes h) j = r.w ∧ V.app (V.app Inputs h) j = r.x ∧
          (n = V.succ j → V.app Prev h = r.u) := by
  obtain ⟨WordStock,ws⟩ := RankClock.Rule5.history_finite_words V V.omega
  have read := history_packet_nominal packets
  obtain ⟨LengthDec,lr,ld⟩ := round_reader .len A V.omega (by
    intro p hp
    obtain ⟨r,e,_,_,kw,_⟩ := (read _).mp hp
    exact ⟨r,e,kw⟩)
  obtain ⟨WordDec,wr,wd⟩ := round_reader .target A WordStock (by
    intro p hp
    obtain ⟨r,e,_,_,kw,tm,_⟩ := (read _).mp hp
    exact ⟨r,e,(ws _).mpr ⟨_,kw,tm⟩⟩)
  obtain ⟨SubtypeDec,sr,sd⟩ := round_reader .subtype A Types (by
    intro p hp
    obtain ⟨r,e,_,_,_,_,_,wt,_⟩ := (read _).mp hp
    exact ⟨r,e,wt⟩)
  obtain ⟨InputDec,xr,xd⟩ := round_reader .raw A X (by
    intro p hp
    obtain ⟨r,e,_,_,_,_,_,_,xx,_⟩ := (read _).mp hp
    exact ⟨r,e,xx⟩)
  obtain ⟨PrevDec,pr,pd⟩ := round_reader .inputType A Types (by
    intro p hp
    obtain ⟨r,e,_,_,_,_,ut,_⟩ := (read _).mp hp
    exact ⟨r,e,ut⟩)
  obtain ⟨LensT,Lens,lm',lread⟩ := history_decoder_rows ld lm wm stock
  obtain ⟨WordsT,Words,wm',wread⟩ := history_decoder_rows wd lm wm stock
  obtain ⟨SubtypesT,Subtypes,sm,sread⟩ := history_decoder_rows sd lm wm stock
  obtain ⟨InputsT,Inputs,xm,xread⟩ := history_decoder_rows xd lm wm stock
  obtain ⟨Prev,pm,pread⟩ := history_decoder_prev pd lm wm stock
  refine ⟨_,LensT,WordsT,SubtypesT,InputsT,WordStock,Prev,Lens,Words,Subtypes,Inputs,
    pm,lm',wm',sm,xm,?_⟩
  intro h hh n
  obtain ⟨zero,prev,last⟩ := pread _ hh
  obtain ⟨lf,lt⟩ := lread _ hh
  obtain ⟨wf,wt⟩ := wread _ hh
  obtain ⟨sf,st⟩ := sread _ hh
  obtain ⟨xf,xt⟩ := xread _ hh
  refine ⟨lf,wf,sf,xf,zero,prev,?_,?_⟩
  · intro j jn
    have hp := ((stock _ hh).2 _ jn).1
    obtain ⟨r,e,_,_,_,tm,_⟩ := (read _).mp hp
    rw [wt _ jn,lt _ jn,e]
    rw [e] at hp
    rw [round_reader_exact wr wd hp,round_reader_exact lr ld hp]
    exact tm
  intro j jn r e
  have hp : V.mem (packet r) A := e ▸ ((stock _ hh).2 _ jn).1
  rw [lt _ jn,wt _ jn,st _ jn,xt _ jn,e]
  refine ⟨round_reader_exact lr ld hp,round_reader_exact wr wd hp,
    round_reader_exact sr sd hp,round_reader_exact xr xd hp,?_⟩
  intro nj
  rw [last _ jn nj,e]
  exact round_reader_exact pr pd hp

end IU13B1.NativeGstar
