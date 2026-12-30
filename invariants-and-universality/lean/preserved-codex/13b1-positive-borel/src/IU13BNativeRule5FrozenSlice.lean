import IU13BNativeRule5FrozenGlobal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}} {δ W EncName Pool Names Part Raw Codes L : V.obj}

theorem finite_restrict (stock : FiniteNames V EncName Pool Names)
    (part : FiniteNames V EncName (V.app W δ) Part) (pool : V.sub (V.app W δ) Pool) :
    ∀ m, V.mem m Part ↔ V.mem m Names ∧
      ∀ j x, V.atPair m j x → V.mem x (V.app W δ) := by
  intro m
  constructor
  · intro mp
    obtain ⟨n,D,nw,mm,r⟩ := (part _).mp mp
    exact ⟨(stock _).mpr ⟨n,D,nw,⟨mm.1,fun _ h =>
      ⟨pool _ (mm.2 _ h).1,(mm.2 _ h).2⟩⟩,r⟩,fun _ _ p => (pair_domain mm p).2⟩
  · rintro ⟨mn,range⟩
    obtain ⟨n,D,nw,mm,r⟩ := (stock _).mp mn
    exact (part _).mpr ⟨n,D,nw,⟨mm.1,fun _ h =>
      ⟨range _ _ (mm.2 _ h).2,(mm.2 _ h).2⟩⟩,r⟩

/-- Every actual threshold t below δ has identical full language
before and after restricting the dictionary pool to Vδ. -/
theorem frozen_languages {LocalCodes : V.obj}
    (d : Inaccessible V δ) (lev : levels V δ W)
    (stock : FiniteNames V EncName Pool Names)
    (part : FiniteNames V EncName (V.app W δ) Part) (pool : V.sub (V.app W δ) Pool)
    (prod : V.Product Raw Names Codes) (localprod : V.Product Raw Part LocalCodes)
    (full : ∀ t, V.mem t δ → ∀ p, V.mem p (V.app L t) ↔
      V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W t) t p) :
    ∀ t, V.mem t δ → ∀ p, V.mem p (V.app L t) ↔
      V.mem p LocalCodes ∧ ordinaryFrozenLanguagePair V (V.app W t) t p := by
  have mem := finite_restrict stock part pool
  intro t td p
  rw [full _ td]
  constructor
  · rintro ⟨pc,sc⟩
    refine ⟨?_,sc⟩
    obtain ⟨c,m,cr,mn,rfl⟩ := (prod _).mp pc
    obtain ⟨a,b,eq,ok⟩ := sc
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    refine (localprod _).mpr ⟨_,_,cr,(mem _).mpr ⟨mn,?_⟩,rfl⟩
    intro j x edge
    exact (ok j x edge).elim (lev.mono d.1.1 (at_top _ _) td x)
      (fun h => h.symm ▸ lev.ordinals d.1.1 (at_top _ _) _ td)
  · rintro ⟨pc,sc⟩
    obtain ⟨c,m,cr,mp,rfl⟩ := (localprod _).mp pc
    exact ⟨(prod _).mpr ⟨_,_,cr,((mem _).mp mp).1,rfl⟩,sc⟩

/-- Work on a common Vδ-valued dictionary substock for the two
moving ranks. This retains the very same S₁, SLow, Free and L. All
subsequent Lq cuts and truth-bank rows may therefore be reused. -/
theorem frozen_two_ranks
    {θ Tower β P F Free EL ER ML MR Mk Fl Fr Bdy Par Var Global namedδ S₁ SLow : V.obj}
    (d : Inaccessible V δ) (lev : levels V δ W)
    (o : V.Ordinal θ) (w : levels V θ Tower)
    (bt : V.mem (V.succ β) (V.succ θ)) (db : V.mem δ β)
    (sy : Frame.Syntax V P Raw)
    (stock : FiniteNames V EncName Pool Names) (en : V.Map EncName V.omega V.omega)
    (pool : V.sub (V.app W δ) Pool) (prod : V.Product Raw Names Codes)
    (lift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (full : ∀ t, V.mem t δ → ∀ p, V.mem p (V.app L t) ↔
      V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W t) t p)
    (gl : ∀ j y, V.atPair Global j y ↔ j = namedδ ∧ y = δ)
    (rd : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    (up : FrozenGlobal V (V.app Tower (V.succ β)) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S₁)
    (lo : FrozenGlobal V (V.app Tower β) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy SLow) :
    let U := V.app Tower (V.succ β)
    let Low := V.app Tower β
    ∃ Part LocalCodes, FiniteNames V EncName (V.app W δ) Part ∧
      V.Product Raw Part LocalCodes ∧
      (∀ m, V.mem m Part ↔ V.mem m Names ∧ ∀ j x, V.atPair m j x → V.mem x (V.app W δ)) ∧
      (∀ c m, V.mem c Raw → V.mem m Part → ∀ i,
        V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i) ∧
      (∀ t, V.mem t δ → ∀ p, V.mem p (V.app L t) ↔
        V.mem p LocalCodes ∧ ordinaryFrozenLanguagePair V (V.app W t) t p) ∧
      DirectTarski V U U V.two (derivedTag V 3) (derivedTag V 4) (derivedTag V 5)
        (derivedTag V 6) (derivedTag V 7) Par Var Global Raw Part S₁ ∧
      DirectTarski V U Low V.two (derivedTag V 3) (derivedTag V 4) (derivedTag V 5)
        (derivedTag V 6) (derivedTag V 7) Par Var Global Raw Part SLow := by
  intro U Low
  obtain ⟨A,part⟩ := finite_names_stock V (V.app W δ) en
  obtain ⟨B,pr⟩ := V.cartesian Raw A
  have mem := finite_restrict stock part pool
  have sub : V.sub A Names := fun _ h => ((mem _).mp h).1
  have bθ := below_top (below_le o bt (at_top _ _))
  have inc : V.sub (V.app W δ) Low := by
    unfold Low
    rw [← w.agree lev o (below_top (below_le o bt (below_top db))) (at_top _ _)]
    exact w.mono o bθ db
  have low := w.mono o bt (at_top _ _)
  have tr := w.trans o bt
  have ru : V.sub Raw U := tr _ (low _ (inc _ (parse_raw_rank d lev sy)))
  have valid (m) (h : V.mem m A) (j x) (r : V.atPair m j x ∨ V.atPair Global j x) :
      V.mem x Low :=
    r.elim (fun a => inc _ (((mem m).mp h).2 _ _ a))
      (fun a => ((gl _ _).mp a).2.symm ▸ w.ordinals o bθ _ db)
  exact ⟨A,B,part,pr,mem,fun _ _ cr mp => lift _ _ cr (sub _ mp),
    frozen_languages d lev stock part pool prod pr full,
    up.on_substock sy tr ru prod sub (fun _ h _ _ r => low _ (valid _ h _ _ r)) rd,
    lo.on_substock sy tr ru prod sub valid rd⟩

end IU13B1.RankClock.Rule5.Scope
