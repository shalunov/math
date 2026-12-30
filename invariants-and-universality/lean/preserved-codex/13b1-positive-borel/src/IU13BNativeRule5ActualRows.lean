import IU13BNativeRule5TarskiPush
import IU13BNativeRule5ParseNames
import IU13BNativeRule5ParseStock
import IU13BNativeRule5DeriveMoving
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

theorem level_power {δ H β W α : V.obj} (d : Inaccessible V δ) (h : levels V δ H)
    (inc : V.sub (V.app H δ) (V.app W β)) (ad : V.mem α δ) :
    V.mem (V.power (V.app H α)) (V.app W β) :=
  inc _ (rank_power_mem d h ((h.2 _ (at_top _ _) _).mpr ⟨α,ad,fun _ x => x⟩))

theorem actual_lower_universe {θ Tower β : V.obj} (o : V.Ordinal θ)
    (w : levels V θ Tower) (bt : V.mem (V.succ β) (V.succ θ)) :
    LowerUniverse V (V.app Tower (V.succ β)) (V.app Tower β) β := by
  obtain ⟨ord,_,largest⟩ := native_largest_ordinal o w bt
  exact ⟨derive_base_rank o w bt,
    ⟨ord.1,ord.2.1,fun _ a _ b => ord.2.2 _ _ a b⟩,
    fun y yu oy => largest y yu ⟨oy.1,oy.2.1,fun _ _ x z => oy.2.2 _ x _ z⟩⟩

/-- Same two rows inside the actual moving scope. The external SLow
is used during separation. Its compressed counterpart T is a set in U. -/
theorem actual_lower_rows
    {δ H θ Tower β α K i P Raw Names Codes F Free L Lq Lower SLow q a h EncName
      Pool Par Var Global namedδ : V.obj}
    (d : Inaccessible V δ) (lev : levels V δ H)
    (o : V.Ordinal θ) (w : levels V θ Tower) (bt : V.mem (V.succ β) (V.succ θ))
    (db : V.mem δ β) (ad : V.mem α δ) (ha : Inaccessible V α)
    (ka : V.mem K α) (ia : V.mem i α)
    (sy : Frame.Syntax V P Raw)
    (stock : FiniteNames V EncName Pool Names) (en : V.Map EncName V.omega V.omega)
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
    (direct : DirectTarski V (V.app Tower (V.succ β)) (V.app Tower β)
      V.two (derivedTag V 3) (derivedTag V 4) (derivedTag V 5) (derivedTag V 6) (derivedTag V 7)
      Par Var Global Raw Names SLow) :
    let U := V.app Tower (V.succ β)
    let Low := V.app Tower β
    let Small := V.app H α
    ∃ e T, V.mem e Low ∧ V.mem T U ∧ Valid V U Low Small V.omega V.empty V.one e ∧
      Packs V Low Small e a ∧ TruthReads V Low Small T SLow ∧
      V.mem (V.app Lq K) U ∧ V.mem (V.app Lower K) U ∧
      V.mem (V.app Lq i) U ∧ V.mem (V.app Lower i) U ∧
      SameRows V U Low Small V.omega V.empty V.one V.two (derivedTag V 3) (derivedTag V 4)
        (derivedTag V 5) (derivedTag V 6) (derivedTag V 7)
        Par Var namedδ δ Raw F EncName q e T K (V.app H K) i (V.app H i)
        (V.app Lq K) (V.app Lower K) (V.app Lq i) (V.app Lower i) := by
  intro U Low Small
  have od := d.1.1
  have bθ := below_le o bt (at_top _ _)
  have bo := ord_mem o bθ
  obtain ⟨Wb,wb⟩ := w.restrict o bθ
  have eqb := w.agree wb o (below_top bθ) (at_top _ _)
  have wlow : levels V β Wb := wb
  have δθ := o.1 _ bθ _ db
  have inc : V.sub (V.app H δ) Low := by
    rw [← w.agree lev o (below_top δθ) (at_top _ _)]
    exact w.mono o (below_top bθ) db
  have tu := w.trans o bt
  have low : V.sub Low U := w.mono o bt (at_top _ _)
  have incl : V.sub (V.app H δ) U := fun _ z => low _ (inc _ z)
  obtain ⟨Wa,wa⟩ := lev.restrict od ad
  have eqa := lev.agree wa od (below_top ad) (at_top _ _)
  have tg : Tags V Small := by unfold Small; rw [eqa]; exact level_tags ha wa
  have sp : V.mem (V.power Small) Low := level_power d lev inc ad
  have sm : V.mem Small Low := inc _ ((lev.2 _ (at_top _ _) _).mpr ⟨α,ad,fun _ x => x⟩)
  have build : ∃ e, V.mem e Low ∧ Valid V U Low Small V.omega V.empty V.one e ∧
      Packs V Low Small e a := by
    change NativePaddedDcpPrefix V Low V.omega V.empty q h a at cut
    have eq : Low = V.app Wb β := eqb
    rw [eq] at cut sp ⊢
    exact pack_valid_prefix bo wlow tg sp qw cut
  obtain ⟨e,el,v,pk⟩ := build
  have code : ∃ T, V.sub T Low ∧ TruthReads V Low Small T SLow := by
    have eq : Low = V.app Wb β := eqb
    rw [eq] at sm ⊢
    exact packed_satisfaction bo wb tg sm
  obtain ⟨T,ts,read⟩ := code
  have power := tu _ (incl _ (rank_power_mem d lev (rank_omega_mem d lev)))
  have wu : V.sub V.omega U := tu _ (incl _ (rank_omega_mem d lev))
  have atRank (t) (ta : V.mem t α) :
      V.mem (V.app Lq t) U ∧ V.mem (V.app Lower t) U ∧
      RankedRows V U Low Small V.omega V.empty V.one V.two (derivedTag V 3) (derivedTag V 4)
        (derivedTag V 5) (derivedTag V 6) (derivedTag V 7) Par Var namedδ δ Raw F EncName
        q e T t (V.app H t) (V.app Lq t) (V.app Lower t) := by
    have td := od.1 _ ad _ ta
    have bounded : V.sub (V.app L t) Small := by
      have r := full t td
      rw [lev.agree wa od (below_top ad) (below_top ta)] at r
      unfold Small
      rw [eqa]
      exact native_packet_bounded_with_unbounded_names ha wa ta
        (wa.trans ha.1.1 (at_top _ _) _ (parse_raw_rank ha wa sy))
        prod (stock.bound en) r
    have target (x : V.obj) (hx : V.mem x (V.app H t) ∨ x = t) :
        V.mem x Pool ∧ V.mem x Low := by
      have xd : V.mem x (V.app H δ) := hx.elim (lev.mono od (at_top _ _) td x)
        (fun eq => eq.symm ▸ lev.ordinals od (at_top _ _) _ td)
      exact ⟨pool _ xd,inc _ xd⟩
    have fits (m) (_mu : V.mem m U) (mn : CanonicalName V U V.omega Low EncName t (V.app H t) m) :
        V.mem m Names ∧ ∀ b, V.mem b Raw → V.mem (V.ordered b m) Small := by
      obtain ⟨mm,ok⟩ := (canonical_iff stock en power target m).mp mn
      exact ⟨mm,fun b br => bounded _ ((full _ td _).mpr
        ⟨(prod _).mpr ⟨b,m,br,mm,rfl⟩,b,m,rfl,ok⟩)⟩
    have frame : PackedFrame V U Low Small V.omega V.empty V.one V.two (derivedTag V 3)
        (derivedTag V 4) (derivedTag V 5) (derivedTag V 6) (derivedTag V 7) Par Var namedδ δ
        Raw EncName t (V.app H t) T := by
      have eq : Low = V.app Wb β := eqb
      change DirectTarski V U Low _ _ _ _ _ _ _ _ _ _ _ _ at direct
      rw [eq] at sp read fits direct ⊢
      exact packed_frame bo wb tu wu tg sp read gl direct fits
    have bs : V.sub (V.app Lq t) Small := fun _ p => bounded _ (((clip _ td _).mp p).1)
    have ls := lev.lift_subset wa od ad
      (show V.sub (V.app Lq t) (V.app Wa α) from fun _ p => eqa ▸ bs _ p)
    refine ⟨incl _ ls,incl _ (rank_subset_mem lev ls (fun p pb => ((lower _ td p).mp pb).1)),
      frame,packets_at d lev o w bt db stock en pool prod lift full clip _ td,bs,?_⟩
    exact (row_iff bs (fun _ ps => read _ _ _ ps el pk)).mpr (lower _ td)
  obtain ⟨cl,ol,rk⟩ := atRank K ka
  obtain ⟨il,bl,ri⟩ := atRank i ia
  exact ⟨e,T,el,(w.2 _ bt _).mpr ⟨β,at_top _ _,ts⟩,v,pk,read,cl,ol,il,bl,rk,ri⟩

end IU13B1.RankClock.Rule5.Scope
