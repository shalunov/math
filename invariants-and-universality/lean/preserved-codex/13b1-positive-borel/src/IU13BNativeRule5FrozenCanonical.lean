import IU13BNativeRule5FrozenCompiler
import IU13BNativeRule5ActualCanonical
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 6000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

/-- The original lower evaluator suffices on its actual full domain.
Restrict the dictionary stock to Vδ for DirectTarski, then reuse the
identical clipped language, truth bank, padded stack and derived E. -/
theorem frozen_canonical
    {δ H θ Tower β α K i P Raw Names Codes F Free L Lq Lower SLow q a h EncName
      Pool Par Var Global namedδ EL ER ML MR Mk Fl Fr Bdy : V.obj}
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
    (rd : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    (lo : FrozenGlobal V (V.app Tower β) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy SLow)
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
  obtain ⟨A,part⟩ := finite_names_stock V (V.app H δ) en
  obtain ⟨B,pr⟩ := V.cartesian Raw A
  have mem := finite_restrict stock part pool
  have sub : V.sub A Names := fun _ h => ((mem _).mp h).1
  have bθ := below_top (below_le o bt (at_top _ _))
  have inc : V.sub (V.app H δ) Low := by
    unfold Low
    rw [← w.agree lev o (below_top (below_le o bt (below_top db))) (at_top _ _)]
    exact w.mono o bθ db
  have tr := w.trans o bt
  have ru : V.sub Raw U :=
    tr _ (w.mono o bt (at_top _ _) _ (inc _ (parse_raw_rank d lev sy)))
  have valid (m) (h : V.mem m A) (j x) (r : V.atPair m j x ∨ V.atPair Global j x) :
      V.mem x Low :=
    r.elim (fun a => inc _ (((mem m).mp h).2 _ _ a))
      (fun p => ((gl _ _).mp p).2.symm ▸ w.ordinals o bθ _ db)
  have direct := lo.on_substock sy tr ru prod sub valid rd
  exact actual_canonical d lev o w bt db ad ha ka ia sy part en (fun _ v => v) pr
    (fun _ _ cr mp => lift _ _ cr (sub _ mp)) (frozen_languages d lev stock part pool prod pr full)
    clip qw cut lower gl direct free pa atE

end IU13B1.RankClock.Rule5.Scope
