import IU13BNativeRule5UniformNamed
import IU13BNativeRule5TestTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 58000000
set_option maxRecDepth 8000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

open Catalogue IU13B2.Dyadic.InternalTree.Loom

theorem uniform_selected_tests
    {δ H θ Tower β K P U Raw Names Codes F Free L Lq Lower SLow q a h EncName
      Pool Par Var Global namedδ EL ER ML MR Mk Fl Fr Bdy : V.obj}
    (d : Inaccessible V δ) (lev : levels V δ H)
    (o : V.Ordinal θ) (w : levels V θ Tower) (bt : V.mem (V.succ β) (V.succ θ))
    (db : V.mem δ β)
    (hk : Inaccessible V K)
    (sy : Frame.Syntax V P Raw)
    (stock : FiniteNames V EncName Pool Names) (book : AddressBook V EncName Var namedδ)
    (pool : V.sub (V.app H δ) Pool) (prod : V.Product Raw Names Codes)
    (lift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ j,
      V.atPair Free (V.ordered c m) j ↔ V.mem j V.omega ∧ V.atPair F c j)
    (full : ∀ t, V.mem t δ → ∀ p, V.mem p (V.app L t) ↔
      V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app H t) t p)
    (clip : ∀ t, V.mem t δ → ∀ p, V.mem p (V.app Lq t) ↔
      V.mem p (V.app L t) ∧ Rule5FreeInPrefix V Free p q)
    (qw : V.mem q V.omega)
    (cut : NativePaddedDcpPrefix V (V.app Tower β) V.omega V.empty q h a)
    (lower : ∀ t, V.mem t δ → typeTruth V (V.app Lq t) SLow a (V.app Lower t))
    (gl : ∀ j y, V.atPair Global j y ↔ j = namedδ ∧ y = δ)
    (rd : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    (lo : FrozenGlobal V (V.app Tower β) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy SLow)

    {Signed : V.obj}
    (free : RawFree V Raw Var F) (hm : V.Map h V.omega U)
    (supports : ∀ i, V.mem i δ → ∃ α E, V.mem i α ∧ V.mem α δ ∧ V.mem K α ∧ Inaccessible V α ∧
      V.mem (derivedCutoff V α) δ ∧ Strength V δ Signed K (derivedCutoff V α) ∧
      DerivedLowerAt V U δ H θ K i α Signed Lq Lower E)
    {S Largest Inside Inacc Stretch Bq tok Payload : V.obj}
    (upper : U = V.app Tower (V.succ β)) (td : V.mem K δ)
    (pr : V.mem Par (V.app H K)) (vr : V.mem Var (V.app H K)) (er : V.mem EncName (V.app H K))
    {β₀ S₀ Sats : V.obj}
    (anchorBound : V.mem (V.succ β₀) (V.succ θ)) (anchorAbove : V.mem δ β₀)
    (anchor : V.atPair Sats (V.succ β₀) S₀)
    (frozen : ∀ ν S, V.mem (V.succ ν) (V.succ θ) → V.mem δ ν → V.atPair Sats (V.succ ν) S →
      FrozenGlobal V (V.app Tower (V.succ ν)) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S)
    (reg : Registries V δ H (V.app Tower (V.succ β₀)) (V.app Tower β₀) P Par Var EncName
      namedδ Codes Free S₀ Largest Inside Inacc Stretch)
    (sat : V.atPair Sats (V.succ β) S)
    (truth : typeTruth V (V.app Lq K) S h Bq)
    (short : ∀ p, V.mem p Bq ↔ V.mem p (V.app Payload tok) ∧ Rule5FreeInPrefix V Free p q)
    (largest : ∀ r, sharpClassSat V.mem (fun y => V.mem y U) r nativeLargestFormula)
    (inacc : RankInaccessibleAt V U δ) :
    OriginalStretch V U Par Var (V.app H V.omega) q K (V.power P)
      (Frame.child V) (Frame.masks V) EncName namedδ δ h ∧
    FrameReads V Free q (V.app Lq K) S h Largest Inside Inacc U (V.app Tower β) δ K ∧
    Rule5Tests V Free q (V.app Lq K) S h Largest Inside Inacc Stretch ∧
    RankedTests V H K q (V.app Lq K) Bq (V.app Payload tok) S h Largest Inside Inacc Stretch := by
  subst U
  obtain ⟨stretch,_⟩ := original_stretch_true d lev o w bt db hk sy stock book.enc pool prod lift
    full clip qw cut lower gl rd lo free hm supports
  obtain ⟨L',I',A',T',r,applyAll⟩ :=
    compile_all_ranks_named d lev o w anchorBound anchorAbove sy free stock pool book gl
      (lev.mono d.1.1 (at_top _ _) td _ pr) (lev.mono d.1.1 (at_top _ _) td _ vr)
      (lev.mono d.1.1 (at_top _ _) td _ er) prod lift rd anchor frozen
  obtain ⟨p,b,i,s,pc,bc,ic,sc,sf,pl',bi',ii',ss',pn,bn,inn,sn,interp⟩ :=
    applyAll K q _ _ td hk qw pr vr er (full K td) (clip K td)
  obtain ⟨_,meaning,lp,bb,ri⟩ := interp β S bt db sat h hm
  have pl := (reg.largest _ _).mpr ((r.largest _ _).mp pl')
  have bi := (reg.inside _ _).mpr ((r.inside _ _).mp bi')
  have ii := (reg.inacc _ _).mpr ((r.inacc _ _).mp ii')
  have ss := (reg.stretch _ _).mpr ((r.stretch _ _).mp ss')
  have read : FrameReads V Free q (V.app Lq K) S h Largest Inside Inacc
      (V.app Tower (V.succ β)) (V.app Tower β) δ K :=
    ⟨⟨_,pl,pc,((clip K td _).mp pc).2,lp⟩,⟨_,bi,bc,((clip K td _).mp bc).2,bb⟩,
      _,ii,ic,((clip K td _).mp ic).2,ri⟩
  have hs := meaning.mpr stretch
  have bθ := below_top (below_le o bt (at_top _ _))
  have dl := w.ordinals o bθ _ db
  have kl := w.ordinals o bθ _ ((ord_mem o (below_le o bt (at_top _ _))).1 _ db _ td)
  have kept (j) (jq : V.mem j q) : V.mem (V.app h j) (V.app Tower β) := by
    obtain ⟨x,hx,ax⟩ := cut.2.1 _ jq
    rw [map_at hm hx]
    exact (pair_domain cut.1 ax).2
  have tests := frame_tests (Stretch := Stretch) read largest dl kl kept inacc ⟨s,ss,sc,sf,hs⟩
  refine ⟨stretch,read,tests,p,b,i,s,pl,bi,ii,ss,?_⟩
  intro x choice
  have all : NamesRank V (V.app H K) K x ∧ V.mem x (V.app Lq K) ∧ V.atPair S x h := by
    rcases choice with rfl|rfl|rfl|rfl
    · exact ⟨pn,pc,lp.mpr largest⟩
    · exact ⟨bn,bc,bb.mpr ⟨dl,kl,kept⟩⟩
    · exact ⟨inn,ic,ri.mpr inacc⟩
    · exact ⟨sn,sc,hs⟩
  have bp := (truth _).mpr all.2
  exact ⟨all.1,all.2.1,all.2.2,bp,((short _).mp bp).1⟩

end IU13B1.RankClock.Rule5.Scope
