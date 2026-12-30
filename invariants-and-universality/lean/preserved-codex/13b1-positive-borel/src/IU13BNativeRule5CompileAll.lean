import IU13BNativeRule5CompileAllRegistry
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5.Scope
open Catalogue
variable {V : ZFCModel.{0}}

/-- Four q-indexed internal relations for a fixed upper evaluator.
Their defining property is agreement at every upper assignment. They
need not exhaust or coincide with a separately specified game registry. -/
structure Registries (V : ZFCModel.{0})
    (δ H U Low P Par Var EncName namedδ Codes Free S Largest Inside Inacc Stretch : V.obj) : Prop where
  largest : Registry V δ H Codes Free U S Largest (fun _ _ _ =>
    ∀ r, sharpClassSat V.mem (fun y => V.mem y U) r nativeLargestFormula)
  inside : Registry V δ H Codes Free U S Inside (fun τ q h =>
    V.mem δ Low ∧ V.mem τ Low ∧ ∀ i, V.mem i q → V.mem (V.app h i) Low)
  inacc : Registry V δ H Codes Free U S Inacc (fun _ _ _ => RankInaccessibleAt V U δ)
  stretch : Registry V δ H Codes Free U S Stretch (fun τ q h =>
    OriginalStretch V U Par Var (V.app H V.omega) q τ (V.power P) (Frame.child V)
      (Frame.masks V) EncName namedδ δ h)

theorem registries_exist {δ H θ Tower β P Raw Par Var EncName namedδ : V.obj}
    (d : Inaccessible V δ) (lev : levels V δ H)
    (o : V.Ordinal θ) (w : levels V θ Tower)
    (bt : V.mem (V.succ β) (V.succ θ)) (db : V.mem δ β)
    (sy : Frame.Syntax V P Raw) (book : AddressBook V EncName Var namedδ)
    (pr : V.mem Par (V.app H δ)) (vr : V.mem Var (V.app H δ)) (er : V.mem EncName (V.app H δ))
    (Codes Free S : V.obj) :
    ∃ Largest Inside Inacc Stretch, Registries V δ H (V.app Tower (V.succ β))
      (V.app Tower β) P Par Var EncName namedδ Codes Free S Largest Inside Inacc Stretch := by
  let U := V.app Tower (V.succ β)
  have tr := w.trans o bt
  have du := w.ordinals o bt δ (below_top db)
  have inc : V.sub (V.app H δ) U := by
    unfold U
    rw [← w.agree lev o (below_top (below_le o bt (below_top db))) (at_top _ _)]
    exact w.mono o bt (below_top db)
  have om := inc _ (rank_omega_mem d lev)
  have st := inc _ ((lev.2 _ (at_top _ _) (V.app H V.omega)).mpr ⟨V.omega,d.2.1,fun _ e => e⟩)
  obtain ⟨P',prod,pw,ch,ma⟩ := derived_masks_rank d lev
  have eq : P' = P := V.laws.ext _ _ (fun t => (prod t).trans (sy.1 t).symm)
  subst P'
  obtain ⟨_,l⟩ := Catalogue.constant V δ U
    (∀ r, sharpClassSat V.mem (fun y => V.mem y U) r nativeLargestFormula)
  obtain ⟨_,b⟩ := Catalogue.inside V δ U (V.app Tower β)
  obtain ⟨_,i⟩ := Catalogue.constant V δ U (RankInaccessibleAt V U δ)
  obtain ⟨_,s⟩ := Catalogue.stretch tr du om (inc _ pr) (inc _ vr) st
    (inc _ pw) (inc _ ch) (inc _ ma) (inc _ er) (tr _ om _ book.globalNat)
  obtain ⟨L,lr⟩ := registry lev Codes Free S l
  obtain ⟨B,br⟩ := registry lev Codes Free S b
  obtain ⟨I,ir⟩ := registry lev Codes Free S i
  obtain ⟨Z,zr⟩ := registry lev Codes Free S s
  exact ⟨L,B,I,Z,lr,br,ir,zr⟩

/-- No new packet stock, restricted language or assignment is chosen.
The same four registries serve all admissible τ and internal arities q.
The generated witnesses are packets of the actual frozen compiler. -/
theorem compile_all_simultaneous
    {δ H θ Tower β P Raw F EncName Pool Names Var namedδ Global Par Codes Free
      EL ER ML MR Mk Fl Fr Bdy S : V.obj}
    (d : Inaccessible V δ) (lev : levels V δ H)
    (o : V.Ordinal θ) (w : levels V θ Tower)
    (bt : V.mem (V.succ β) (V.succ θ)) (db : V.mem δ β)
    (sy : Frame.Syntax V P Raw) (rawFree : RawFree V Raw Var F)
    (finite : FiniteNames V EncName Pool Names) (pool : V.sub (V.app H δ) Pool)
    (book : AddressBook V EncName Var namedδ)
    (gl : ∀ j x, V.atPair Global j x ↔ j = namedδ ∧ x = δ)
    (prδ : V.mem Par (V.app H δ)) (vrδ : V.mem Var (V.app H δ))
    (erδ : V.mem EncName (V.app H δ))
    (prod : V.Product Raw Names Codes)
    (freeLift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (dec : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    (frozen : FrozenGlobal V (V.app Tower (V.succ β)) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S) :
    ∃ Largest Inside Inacc Stretch,
      Registries V δ H (V.app Tower (V.succ β)) (V.app Tower β) P Par Var EncName
        namedδ Codes Free S Largest Inside Inacc Stretch ∧
      ∀ τ q L Lq, V.mem τ δ → Inaccessible V τ → V.mem q V.omega →
        V.mem Par (V.app H τ) → V.mem Var (V.app H τ) → V.mem EncName (V.app H τ) →
        (∀ p, V.mem p L ↔ V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app H τ) τ p) →
        (∀ p, V.mem p Lq ↔ V.mem p L ∧ Rule5FreeInPrefix V Free p q) →
        ∃ p b i s, V.mem p Lq ∧ V.mem b Lq ∧ V.mem i Lq ∧ V.mem s Lq ∧
          Rule5FreeInPrefix V Free s q ∧
          V.atPair Largest q p ∧ V.atPair Inside q b ∧ V.atPair Inacc q i ∧ V.atPair Stretch q s ∧
          NamesRank V (V.app H τ) τ p ∧ NamesRank V (V.app H τ) τ b ∧
          NamesRank V (V.app H τ) τ i ∧ NamesRank V (V.app H τ) τ s ∧
          ∀ h, V.Map h V.omega (V.app Tower (V.succ β)) →
            FrameReads V Free q Lq S h Largest Inside Inacc (V.app Tower (V.succ β))
              (V.app Tower β) δ τ ∧
            (V.atPair S s h ↔ OriginalStretch V (V.app Tower (V.succ β)) Par Var
              (V.app H V.omega) q τ (V.power P) (Frame.child V) (Frame.masks V) EncName namedδ δ h) := by
  obtain ⟨Largest,Inside,Inacc,Stretch,r⟩ :=
    registries_exist d lev o w bt db sy book prδ vrδ erδ Codes Free S
  refine ⟨_,_,_,_,r,?_⟩
  intro τ q L Lq td ht qw pr vr er full clip
  have tr := w.trans o bt
  have du := w.ordinals o bt δ (below_top db)
  have inc : V.sub (V.app H δ) (V.app Tower (V.succ β)) := by
    rw [← w.agree lev o (below_top (below_le o bt (below_top db))) (at_top _ _)]
    exact w.mono o bt (below_top db)
  obtain ⟨Nm,nm,scope,vars,dict⟩ :=
    address_book_dictionary d lev td ht tr du inc pool finite book gl sy qw pr vr er
  obtain ⟨k,ki⟩ := Frame.identity_exists V
  have rows := frozen_upper_rows d lev o w bt db td sy ki rawFree prod nm scope gl dec frozen
  obtain ⟨p,b,i,pp,bp,ip⟩ := Frame.compile_tests o w bt db rows vars qw dict.dd.2 dict.kk.2
  obtain ⟨s,sp⟩ := compile_stretch rows vars tr qw dict
  obtain ⟨j,_,_,rd⟩ := dict.kk.2
  have hit : V.atPair Nm j τ := by
    rcases (rd τ).mpr rfl with a|a
    · exact a
    exact (not_self V δ (((gl _ _).mp a).2 ▸ td)).elim
  have pack {c : V.obj} {T : V.obj → Prop}
      (h : Frame.Compiled V Raw (V.app Tower (V.succ β)) S F Nm q c T) :
      V.mem c Lq ∧ Rule5FreeInPrefix V Free c q ∧ V.mem c Codes ∧ NamesRank V (V.app H τ) τ c := by
    obtain ⟨z,f⟩ := h.in_language prod nm scope freeLift
      (fun x => (clip x).trans (and_congr (full x) Iff.rfl))
    obtain ⟨raw,_,e,_⟩ := h.1
    exact ⟨z,f,((full _).mp ((clip _).mp z).1).1,raw,Nm,e,scope,j,hit⟩
  obtain ⟨pc,pf,pcd,pn⟩ := pack pp
  obtain ⟨bc,bf,bcd,bn⟩ := pack bp
  obtain ⟨ic,ifree,icd,inn⟩ := pack ip
  obtain ⟨sc,sf,scd,sn⟩ := pack sp
  have l := r.largest.add td qw pcd pf pn pp.2
  have a := r.inside.add td qw bcd bf bn bp.2
  have u := r.inacc.add td qw icd ifree inn ip.2
  have t := r.stretch.add td qw scd sf sn sp.2
  exact ⟨p,b,i,s,pc,bc,ic,sc,sf,l,a,u,t,pn,bn,inn,sn,fun h hm =>
    ⟨⟨⟨p,l,pc,pf,pp.2 _ hm⟩,⟨b,a,bc,bf,bp.2 _ hm⟩,i,u,ic,ifree,ip.2 _ hm⟩,sp.2 _ hm⟩⟩

end IU13B1.RankClock.Rule5.Scope
