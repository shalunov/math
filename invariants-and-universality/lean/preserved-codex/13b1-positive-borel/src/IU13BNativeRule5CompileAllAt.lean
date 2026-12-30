import IU13BNativeRule5AddressBook
import IU13BNativeRule5FrozenCompiler
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

/-- All four syntax roots use one actual name dictionary and the upper
Tarski table on the assignment from the selected move. -/
theorem compile_all_at
    {δ H θ Tower β τ P Raw F EncName Pool Names Var namedδ Global q Par Codes Free L Lq
      EL ER ML MR Mk Fl Fr Bdy S h : V.obj}
    (d : Inaccessible V δ) (lev : levels V δ H)
    (o : V.Ordinal θ) (w : levels V θ Tower)
    (bt : V.mem (V.succ β) (V.succ θ)) (db : V.mem δ β)
    (td : V.mem τ δ) (ht : Inaccessible V τ)
    (sy : Frame.Syntax V P Raw) (rawFree : RawFree V Raw Var F)
    (finite : FiniteNames V EncName Pool Names) (pool : V.sub (V.app H δ) Pool)
    (book : AddressBook V EncName Var namedδ)
    (gl : ∀ j x, V.atPair Global j x ↔ j = namedδ ∧ x = δ)
    (qw : V.mem q V.omega)
    (pr : V.mem Par (V.app H τ)) (vr : V.mem Var (V.app H τ)) (er : V.mem EncName (V.app H τ))
    (prod : V.Product Raw Names Codes)
    (freeLift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (full : ∀ p, V.mem p L ↔ V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app H τ) τ p)
    (clip : ∀ p, V.mem p Lq ↔ V.mem p L ∧ Rule5FreeInPrefix V Free p q)
    (dec : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    (frozen : FrozenGlobal V (V.app Tower (V.succ β)) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S)
    (hm : V.Map h V.omega (V.app Tower (V.succ β))) :
    ∃ p b i s, V.mem p Lq ∧ V.mem b Lq ∧ V.mem i Lq ∧ V.mem s Lq ∧
      Rule5FreeInPrefix V Free s q ∧
      FrameReads V Free q Lq S h (Frame.register V q p) (Frame.register V q b)
        (Frame.register V q i) (V.app Tower (V.succ β)) (V.app Tower β) δ τ ∧
      (V.atPair S s h ↔ OriginalStretch V (V.app Tower (V.succ β)) Par Var (V.app H V.omega)
        q τ (V.power P) (Frame.child V) (Frame.masks V) EncName namedδ δ h) ∧
      ∀ Largest Inside Inacc, V.atPair Largest q p → V.atPair Inside q b → V.atPair Inacc q i →
        FrameReads V Free q Lq S h Largest Inside Inacc
          (V.app Tower (V.succ β)) (V.app Tower β) δ τ := by
  have tr := w.trans o bt
  have du := w.ordinals o bt δ (below_top db)
  have inc : V.sub (V.app H δ) (V.app Tower (V.succ β)) := by
    rw [← w.agree lev o (below_top (below_le o bt (below_top db))) (at_top _ _)]
    exact w.mono o bt (below_top db)
  obtain ⟨Nm,nm,scope,vars,dict⟩ :=
    address_book_dictionary d lev td ht tr du inc pool finite book gl sy qw pr vr er
  obtain ⟨k,ki⟩ := Frame.identity_exists V
  have rows := frozen_upper_rows d lev o w bt db td sy ki rawFree prod nm scope gl dec frozen
  obtain ⟨p,b,i,pc,bc,ic,read⟩ := register_frame o w bt db rows vars qw
    dict.dd.2 dict.kk.2 prod nm scope freeLift full clip
  obtain ⟨s,sc,sf,stretch⟩ := register_stretch rows vars tr qw dict prod nm scope freeLift
    (fun c => (clip c).trans (and_congr (full c) Iff.rfl))
  exact ⟨p,b,i,s,pc,bc,ic,sc,sf,(read _ hm).1,(stretch _ hm).1,(read _ hm).2⟩

end IU13B1.RankClock.Rule5.Scope
