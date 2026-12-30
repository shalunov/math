import IU13BNativeRule5SignedShort
import IU13BNativeRule5FrozenCanonical
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 58000000
set_option maxRecDepth 8000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

/-- Construct the actual bounded stretch witness and read the same
graph when its arity is recoverable. q remains explicit on the moving
rank so the whole assignment graph need not belong to that rank. -/
theorem original_stretch_true
    {δ H θ Tower β K P Raw Names Codes F Free L Lq Lower SLow q a h EncName
      Pool Par Var Global namedδ EL ER ML MR Mk Fl Fr Bdy : V.obj}
    (d : Inaccessible V δ) (lev : levels V δ H)
    (o : V.Ordinal θ) (w : levels V θ Tower) (bt : V.mem (V.succ β) (V.succ θ))
    (db : V.mem δ β)
    (hk : Inaccessible V K)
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
    (rd : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    (lo : FrozenGlobal V (V.app Tower β) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy SLow)

    {Signed : V.obj}
    (free : RawFree V Raw Var F) (hm : V.Map h V.omega (V.app Tower (V.succ β)))
    (supports : ∀ i, V.mem i δ → ∃ α E, V.mem i α ∧ V.mem α δ ∧ V.mem K α ∧ Inaccessible V α ∧
      V.mem (derivedCutoff V α) δ ∧ Strength V δ Signed K (derivedCutoff V α) ∧
      DerivedLowerAt V (V.app Tower (V.succ β)) δ H θ K i α Signed Lq Lower E) :
    let U := V.app Tower (V.succ β)
    let Low := V.app Tower β
    OriginalStretch V U Par Var (V.app H V.omega) q K (V.power P)
      (Frame.child V) (Frame.masks V) EncName namedδ δ h ∧
    (GraphPrefix V U Low V.omega V.empty q a → ∀ i, V.mem i δ →
      ∃ α E, V.mem i α ∧ V.mem α δ ∧ V.mem K α ∧ Inaccessible V α ∧
        DerivedLowerAt V U δ H θ K i α Signed Lq Lower E ∧
        ScopedCanonicalPackedStrengthNames V U Low V.omega Par Var β i a K α E
          (V.power P) (Frame.child V) (Frame.masks V) EncName namedδ δ) := by
  intro U Low
  have dθ := below_le o bt (below_top db)
  have tr := w.trans o bt
  have inc : V.sub (V.app H δ) U := by
    rw [← w.agree lev o (below_top dθ) (at_top _ _)]
    exact w.mono o bt (below_top db)
  obtain ⟨t,tu,tl,v,pk,retained,padded⟩ := actual_prefix d lev o w bt db qw hm cut
  have atRow (i) (id : V.mem i δ) :
      ∃ α E e, V.mem i α ∧ V.mem α δ ∧ V.mem K α ∧ Inaccessible V α ∧
        DerivedLowerAt V U δ H θ K i α Signed Lq Lower E ∧ V.mem e Low ∧
        SamePackedStack V U Low V.omega V.empty V.one (V.app H V.omega) t (V.app H α) e ∧
        CanonicalAt V U Low V.omega Par Var β i q e K α E (V.power P) (Frame.child V)
          (Frame.masks V) EncName namedδ δ (V.app H α) V.empty V.one ∧
        (GraphPrefix V U Low V.omega V.empty q a →
          ScopedCanonicalPackedStrengthNames V U Low V.omega Par Var β i a K α E
            (V.power P) (Frame.child V) (Frame.masks V) EncName namedδ δ) := by
    obtain ⟨α,E,ia,ad,ka,ha,_,_,atE⟩ := supports i id
    obtain ⟨e,el,_,same,ready⟩ := frozen_canonical d lev o w bt db ad ha ka ia sy
      stock en pool prod lift full clip qw cut lower gl rd lo free pk atE
    have keep := atE
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,st⟩ := keep
    exact ⟨α,E,e,ia,ad,ka,ha,atE,el,same,
      ready (st.project_all d lev tr inc o dθ hk ka ad ha _ ia)⟩
  have lu : V.mem Low U := (w.2 _ bt _).mpr ⟨β,at_top _ _,fun _ x => x⟩
  refine ⟨⟨t,tu,retained,Low,lu,β,w.ordinals o bt _ (at_top _ _),
    actual_lower_universe o w bt,tl,v,padded,?_⟩,?_⟩
  · intro i id
    obtain ⟨α,E,e,ia,ad,_,_,atE,el,same,good,_⟩ := atRow i id
    obtain ⟨au,eu,_,inside,rank,su,_⟩ := atE
    exact ⟨α,au,E,eu,_,su,e,el,ia,ad,inside,rank,same,good⟩
  · intro gp i id
    obtain ⟨α,E,_,ia,ad,ka,ha,atE,_,_,_,graph⟩ := atRow i id
    exact ⟨α,E,ia,ad,ka,ha,atE,graph gp⟩

end IU13B1.RankClock.Rule5.Scope
