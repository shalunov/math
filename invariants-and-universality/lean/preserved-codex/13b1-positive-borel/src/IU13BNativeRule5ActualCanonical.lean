import IU13BNativeRule5OriginalParameter
import IU13BNativeRule5ParseRegistry
import IU13BNativeScopedCanonicalPackedStrengthNames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 6000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}


theorem selected_graph_prefix {U Low k h a : V.obj}
    (kw : V.mem k V.omega) (hm : V.Map h V.omega U)
    (cut : NativePaddedDcpPrefix V Low V.omega V.empty (V.succ k) h a)
    (last : V.app h k ≠ V.empty) :
    GraphPrefix V U Low V.omega V.empty (V.succ k) a := by
  obtain ⟨x,hx,ax⟩ := cut.2.1 k (at_top _ _)
  refine ⟨cut.1,cut.2.2,k,kw,V.app a k,(cut.1.2 _ kw).1,fun _ _ => V.mem_succ _ _,
    (cut.1.2 _ kw).2,?_⟩
  rw [map_at cut.1 ax,← map_at hm hx]
  exact last

/-- The graph and compressed versions use the same e, the same q,
the same lower truth rows and the same derived tower E. -/
theorem actual_canonical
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
      Par Var Global Raw Names SLow)
    {E Signed t : V.obj}
    (free : RawFree V Raw Var F)
    (pa : Packs V (V.app Tower β) (V.app H V.omega) t a)
    (atE : DerivedLowerAt V (V.app Tower (V.succ β)) δ H θ K i α Signed Lq Lower E) :
    let U := V.app Tower (V.succ β)
    let Low := V.app Tower β
    ∃ e, V.mem e Low ∧ FieldEquality V U Low V.omega V.empty V.one (V.app H α) a e ∧
      SamePackedStack V U Low V.omega V.empty V.one (V.app H V.omega) t (V.app H α) e ∧
      (Projected V U V.omega V.empty V.one V.two K α E (V.app H α)
        (V.app Lower K) (V.app Lq i) (V.app Lower i) →
      CanonicalAt V U Low V.omega Par Var β i q e K α E (V.power P) (Frame.child V)
        (Frame.masks V) EncName namedδ δ (V.app H α) V.empty V.one ∧
      (GraphPrefix V U Low V.omega V.empty q a →
        ScopedCanonicalPackedStrengthNames V U Low V.omega Par Var β i a K α E
          (V.power P) (Frame.child V) (Frame.masks V) EncName namedδ δ)) := by
  intro U Low
  obtain ⟨e,T,el,tu,v,pk,_,lu,ou,cu,bu,rows⟩ :=
    actual_lower_rows d lev o w bt db ad ha ka ia sy stock en pool prod lift full clip qw cut lower gl direct
  have inc : V.sub (V.app H δ) U := by
    rw [← w.agree lev o (below_top (below_le o bt (below_top db))) (at_top _ _)]
    exact w.mono o bt (below_top db)
  obtain ⟨_,_,_,raw,fu,parse,grammar⟩ := parse_and_free d lev (w.trans o bt) inc sy free
  obtain ⟨_,_,_,_,_,su,ra,ku,rk,iu,ri,_⟩ := atE
  have tr := w.trans o (below_top (below_le o bt (at_top _ _)))
  have field : FieldEquality V U Low V.omega V.empty V.one (V.app H α) a e :=
    fun _ jw _ xl => (packed_entry tr pk jw xl).symm
  refine ⟨e,el,field,same_actual_stack tr pa pk,?_⟩
  intro projection
  have good : CanonicalAt V U Low V.omega Par Var β i q e K α E (V.power P) (Frame.child V)
      (Frame.masks V) EncName namedδ δ (V.app H α) V.empty V.one := by
    exact ⟨V.two,Frame.tag_nat V 2,derivedTag V 3,Frame.tag_nat V 3,derivedTag V 4,Frame.tag_nat V 4,
      derivedTag V 5,Frame.tag_nat V 5,derivedTag V 6,Frame.tag_nat V 6,derivedTag V 7,Frame.tag_nat V 7,
      derive_numerals V _,derive_base_rank o w bt,ka,ia,ad,ra,v,_,ku,_,iu,Raw,raw,F,fu,T,tu,
      _,lu,_,ou,_,cu,_,bu,rk,ri,parse,grammar,rows,projection⟩
  exact ⟨good,fun graph => ⟨V.empty,Frame.tag_nat V 0,V.one,Frame.tag_nat V 1,q,qw,
    V.app H α,su,e,el,graph,field,good⟩⟩

end IU13B1.RankClock.Rule5.Scope
