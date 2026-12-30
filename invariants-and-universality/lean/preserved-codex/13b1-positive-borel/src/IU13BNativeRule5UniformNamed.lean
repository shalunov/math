import IU13BNativeRule5Uniform
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 45000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5.Scope
open Catalogue _root_.IU13B1.RankClock.Rule5.Frame.Uniform
variable {V : ZFCModel.{0}}

/-- The four registries are determined at a single anchor β₀, S₀.
Actual syntax roots are allocated before choosing any moving β, its
evaluator or its assignment. Qualification at the anchor alone is not
used to infer truth elsewhere. Each emitted root is certified separately
at every upper universe and evaluator present in Sats. -/
theorem compile_all_ranks_named
    {δ H θ Tower β₀ P Raw F EncName Pool Names Var namedδ Global Par Codes Free
      EL ER ML MR Mk Fl Fr Bdy S₀ Sats : V.obj}
    (d : Inaccessible V δ) (lev : levels V δ H)
    (o : V.Ordinal θ) (w : levels V θ Tower)
    (bt : V.mem (V.succ β₀) (V.succ θ)) (db : V.mem δ β₀)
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
    (anchor : V.atPair Sats (V.succ β₀) S₀)
    (frozen : ∀ β S, V.mem (V.succ β) (V.succ θ) → V.mem δ β → V.atPair Sats (V.succ β) S →
      FrozenGlobal V (V.app Tower (V.succ β)) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S) :
    ∃ Largest Inside Inacc Stretch,
      Registries V δ H (V.app Tower (V.succ β₀)) (V.app Tower β₀) P Par Var EncName
        namedδ Codes Free S₀ Largest Inside Inacc Stretch ∧
      ∀ τ q L Lq, V.mem τ δ → Inaccessible V τ → V.mem q V.omega →
        V.mem Par (V.app H τ) → V.mem Var (V.app H τ) → V.mem EncName (V.app H τ) →
        (∀ p, V.mem p L ↔ V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app H τ) τ p) →
        (∀ p, V.mem p Lq ↔ V.mem p L ∧ Rule5FreeInPrefix V Free p q) →
        ∃ p b i s, V.mem p Lq ∧ V.mem b Lq ∧ V.mem i Lq ∧ V.mem s Lq ∧
          Rule5FreeInPrefix V Free s q ∧
          V.atPair Largest q p ∧ V.atPair Inside q b ∧ V.atPair Inacc q i ∧ V.atPair Stretch q s ∧
          NamesRank V (V.app H τ) τ p ∧ NamesRank V (V.app H τ) τ b ∧
          NamesRank V (V.app H τ) τ i ∧ NamesRank V (V.app H τ) τ s ∧
          ∀ β S, V.mem (V.succ β) (V.succ θ) → V.mem δ β → V.atPair Sats (V.succ β) S →
            ∀ h, V.Map h V.omega (V.app Tower (V.succ β)) →
            FrameReads V Free q Lq S h Largest Inside Inacc (V.app Tower (V.succ β))
              (V.app Tower β) δ τ ∧
            (V.atPair S s h ↔ OriginalStretch V (V.app Tower (V.succ β)) Par Var
              (V.app H V.omega) q τ (V.power P) (Frame.child V) (Frame.masks V) EncName namedδ δ h) ∧
            (V.atPair S p h ↔ ∀ r, sharpClassSat V.mem (fun y => V.mem y (V.app Tower (V.succ β)))
              r nativeLargestFormula) ∧
            (V.atPair S b h ↔ V.mem δ (V.app Tower β) ∧ V.mem τ (V.app Tower β) ∧
              ∀ j, V.mem j q → V.mem (V.app h j) (V.app Tower β)) ∧
            (V.atPair S i h ↔ RankInaccessibleAt V (V.app Tower (V.succ β)) δ) := by
  obtain ⟨Largest,Inside,Inacc,Stretch,r⟩ :=
    registries_exist d lev o w bt db sy book prδ vrδ erδ Codes Free S₀
  refine ⟨_,_,_,_,r,?_⟩
  intro τ q L Lq td ht qw pr vr er full clip
  have tr := w.trans o bt
  have du := w.ordinals o bt δ (below_top db)
  have inc : V.sub (V.app H δ) (V.app Tower (V.succ β₀)) := by
    rw [← w.agree lev o (below_top (below_le o bt (below_top db))) (at_top _ _)]
    exact w.mono o bt (below_top db)
  obtain ⟨Nm,nm,scope,vars,dict⟩ :=
    address_book_dictionary d lev td ht tr du inc pool finite book gl sy qw pr vr er
  obtain ⟨k,ki⟩ := Frame.identity_exists V
  obtain ⟨X,x⟩ := window (δ := δ) w Sats
  have at0 := (x _ _).mpr ⟨β₀,bt,db,anchor,rfl⟩
  have rows : Frame.Uniform.Family V P Raw k X F Nm Var Global := by
    refine ⟨sy,ki,?_⟩
    intro U S us
    obtain ⟨β,b,dβ,v,rfl⟩ := (x U S).mp us
    exact frozen_upper_rows d lev o w b dβ td sy ki rawFree prod nm scope gl dec
      (frozen β S b dβ v)
  have trAll : ∀ U S, V.atPair X U S → V.isTrans U := by
    intro U S us
    obtain ⟨β,b,_,_,rfl⟩ := (x U S).mp us
    exact w.trans o b
  have names := stock (X := X) dict (by
    intro U S us j y h
    obtain ⟨β,b,dβ,_,rfl⟩ := (x U S).mp us
    have incl : V.sub (V.app H δ) (V.app Tower (V.succ β)) := by
      rw [← w.agree lev o (below_top (below_le o b (below_top dβ))) (at_top _ _)]
      exact w.mono o b (below_top dβ)
    rcases h with p|p
    · apply incl
      exact (scope _ _ p).elim (lev.mono d.1.1 (at_top _ _) td y)
        (fun eq => eq.symm ▸ lev.ordinals d.1.1 (at_top _ _) _ td)
    exact ((gl _ _).mp p).2.symm ▸ w.ordinals o b _ (below_top dβ))
  obtain ⟨p,b,i,frame⟩ := frame_many rows vars trAll qw names.dd names.kk.2
  obtain ⟨s,stretch⟩ := stretch_many rows vars trAll qw names
  obtain ⟨pp,bp,ip⟩ := frame _ _ at0
  have sp := stretch _ _ at0
  obtain ⟨j,_,_,rd⟩ := dict.kk.2
  have hit : V.atPair Nm j τ := by
    rcases (rd τ).mpr rfl with a|a
    · exact a
    exact (not_self V δ (((gl _ _).mp a).2 ▸ td)).elim
  have pack {c : V.obj} {T : V.obj → Prop}
      (h : Frame.Compiled V Raw (V.app Tower (V.succ β₀)) S₀ F Nm q c T) :
      V.mem c Lq ∧ Rule5FreeInPrefix V Free c q ∧ V.mem c Codes ∧ NamesRank V (V.app H τ) τ c := by
    obtain ⟨z,f⟩ := h.in_language prod nm scope freeLift
      (fun x => (clip x).trans (and_congr (full x) Iff.rfl))
    obtain ⟨raw,_,e,_⟩ := h.1
    exact ⟨z,f,((full _).mp ((clip _).mp z).1).1,raw,Nm,e,scope,j,hit⟩
  obtain ⟨pc,pf,pcd,pn⟩ := pack pp
  obtain ⟨bc,bf,bcd,bn⟩ := pack bp
  obtain ⟨ic,ifree,icd,inn⟩ := pack ip
  obtain ⟨sc,sf,scd,sn⟩ := pack sp
  have l := r.largest.add td qw pcd pf pn (fun g gm => (pp.2 _ gm).trans (largest_read o w bt))
  have a := r.inside.add td qw bcd bf bn (fun g gm => (bp.2 _ gm).trans (inside_read o w bt))
  have u := r.inacc.add td qw icd ifree inn ip.2
  have t := r.stretch.add td qw scd sf sn sp.2
  refine ⟨p,b,i,s,pc,bc,ic,sc,sf,l,a,u,t,pn,bn,inn,sn,?_⟩
  intro β S bθ dβ sat h hm
  have atβ := (x _ _).mpr ⟨β,bθ,dβ,sat,rfl⟩
  obtain ⟨hp,hb,hi⟩ := frame _ _ atβ
  exact ⟨⟨⟨p,l,pc,pf,(hp.2 _ hm).trans (largest_read o w bθ)⟩,
    ⟨b,a,bc,bf,(hb.2 _ hm).trans (inside_read o w bθ)⟩,i,u,ic,ifree,hi.2 _ hm⟩,
    (stretch _ _ atβ).2 _ hm,(hp.2 _ hm).trans (largest_read o w bθ),
    (hb.2 _ hm).trans (inside_read o w bθ),hi.2 _ hm⟩

end IU13B1.RankClock.Rule5.Scope


