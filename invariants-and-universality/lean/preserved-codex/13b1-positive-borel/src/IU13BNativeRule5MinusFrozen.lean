import IU13BNativeRule5MinusTranslate
import IU13BNativeRule5Minus
import IU13BNativeRule5AddressStock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 65000000
set_option maxRecDepth 9000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope.Minus
open _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}}
  {Raw Names Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S T P F m U H : V.obj}

theorem frozen_eval (sy : Frame.Syntax V P Raw) (tr : V.isTrans U) (ru : V.sub Raw U)
    (prod : V.Product Raw Names Codes) (mn : V.mem m Names)
    (valid : ∀ j x, V.atPair m j x ∨ V.atPair Global j x → V.mem x H)
    (rd : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    (ev : FrozenGlobal V H Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S) :
    Eval V Raw H S m Par Var Global := by
  have eq (n) (h : V.mem n (V.singleton m)) : n = m :=
    ((V.laws.pair_spec _ _ _).mp h).elim id id
  have sub : V.sub (V.singleton m) Names := fun _ h => (eq _ h).symm ▸ mn
  have direct := ev.on_substock sy tr ru prod sub (by
    intro n ms
    rw [eq n ms]
    exact valid) rd
  exact fun _ _ _ _ cr gm => literal_eval_iff sy tr ru direct
    ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) valid cr gm

/-- The dictionary is unchanged. No new free slot is introduced and
the very same output works for every pair of assignments agreeing on
the original support, including assignments at nonstandard indices. -/
def Works (V : ZFCModel.{0}) (Ω Raw Names U H S T F p r : V.obj) :=
  ∃ c d m, V.mem c Raw ∧ V.mem d Raw ∧ V.mem m Names ∧ p = V.ordered c m ∧
    r = V.ordered d m ∧ (∀ j, V.mem j Ω → V.atPair F d j → V.atPair F c j) ∧
    ∀ g f, V.Map g Ω U → V.Map f Ω H → Agree V Ω F c g f →
      (V.atPair S r g ↔ V.atPair T p f)

theorem frozen_map
    {δ W θ Tower β τ Pool EncName namedδ Free L Lq q : V.obj}
    (d : Inaccessible V δ) (lev : levels V δ W)
    (o : V.Ordinal θ) (w : levels V θ Tower)
    (bt : V.mem (V.succ β) (V.succ θ)) (db : V.mem δ β) (td : V.mem τ δ)
    (prod : V.Product Raw Names Codes)
    (finite : FiniteNames V EncName Pool Names)
    (lift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ j,
      V.atPair Free (V.ordered c m) j ↔ V.mem j V.omega ∧ V.atPair F c j)
    (sy : Frame.Syntax V P Raw) (free : RawFree V Raw Var F)
    (book : AddressBook V EncName Var namedδ)
    (gl : ∀ j x, V.atPair Global j x ↔ j = namedδ ∧ x = δ)
    (dec : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    (lo : FrozenGlobal V (V.app Tower β) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy T)
    (hi : FrozenGlobal V (V.app Tower (V.succ β)) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S)
    (full : ∀ p, V.mem p L ↔ V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W τ) τ p)
    (lang : ∀ p, V.mem p Lq ↔ V.mem p L ∧ Rule5FreeInPrefix V Free p q) :
    ∃ J, V.Map J Lq Lq ∧ ∀ p, V.mem p Lq →
      Works V V.omega Raw Names (V.app Tower (V.succ β)) (V.app Tower β) S T F p (V.app J p) := by
  let U := V.app Tower (V.succ β)
  let H := V.app Tower β
  have br := below_top (below_le o bt (succ_here V β))
  have sub : V.sub H U := w.mono o bt (succ_here V β)
  have inc : V.sub (V.app W δ) H := by
    rw [← w.agree lev o (below_top (below_le o br db)) (at_top _ _)]
    exact w.mono o br db
  have tr := w.trans o bt
  have ru := tr _ (sub _ (inc _ (parse_raw_rank d lev sy)))
  obtain ⟨k,id⟩ := identity_exists V
  obtain ⟨x,xp⟩ := blank sy id
  obtain ⟨r,rel⟩ := V.relate Lq Lq (push V.omega (push Raw (push Names (push U (push H
    (push S (push T (V.env F))))))))
    (fun s => Works V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0) (s 1))
    (by unfold Works Agree; sets16410)
  change V.Rel Lq Lq r (Works V V.omega Raw Names U H S T F) at rel
  apply select rel
  intro p pl
  obtain ⟨lp,pref⟩ := (lang _).mp pl
  obtain ⟨pc,c,m,rfl,scope⟩ := (full _).mp lp
  obtain ⟨c',m',cr,mn,eq⟩ := (prod _).mp pc
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  have valid (j y) (rd : V.atPair m j y ∨ V.atPair Global j y) : V.mem y H := by
    rcases rd with h|h
    · apply inc
      exact (scope j y h).elim (lev.mono d.1.1 (at_top _ _) td y)
        (fun e => e.symm ▸ lev.ordinals d.1.1 (at_top _ _) _ td)
    exact ((gl _ _).mp h).2.symm ▸ w.ordinals o br _ db
  have vu := fun j y h => sub _ (valid j y h)
  have R := frozen_compiler_rows sy id free tr ru prod mn vu dec hi
  have vars : Variables V Var m Global := by
    obtain ⟨_,_,_,mm,dom⟩ := (finite m).mp mn
    intro j jw
    obtain ⟨t,tw,v,ne⟩ := book.variables _ jw
    refine ⟨t,tw,v,?_,fun y h => ne ((gl _ _).mp h).1⟩
    intro y my
    obtain ⟨a,_,ot⟩ := dom _ (pair_domain mm my).1
    exact book.privateVar _ _ ot _ ((v j).mpr rfl)
  obtain ⟨e,l,i,_,_,_,rfl,_⟩ := (sy.2 _).mp cr
  have ct := translate R (frozen_eval sy tr ru prod mn valid dec lo)
    (frozen_eval sy tr ru prod mn vu dec hi) free sub
    (emit_slot o w bt R vars V.laws.infinity.1.1) cr
  obtain ⟨E,n,j,en,_,_,jn,read⟩ := ct _ _ xp
  obtain ⟨sem,slots⟩ := read E n en (fun _ _ _ _ => Iff.rfl)
  have nr := root sy id en (V.omega_ord.1 _ en.1 _ jn)
  refine ⟨V.ordered (raw V E k j) m,(lang _).mpr ⟨(full _).mpr ⟨(prod _).mpr
    ⟨_,_,nr,mn,rfl⟩,_,_,rfl,scope⟩,?_⟩,_,_,_,cr,nr,mn,rfl,rfl,slots,sem⟩
  intro b fb
  obtain ⟨bw,bj⟩ := (lift _ _ nr mn b).mp fb
  exact pref _ ((lift _ _ cr mn b).mpr ⟨bw,slots _ bw bj⟩)

theorem read_prefix {p r g a q Free : V.obj}
    (lift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ j,
      V.atPair Free (V.ordered c m) j ↔ V.mem j V.omega ∧ V.atPair F c j)
    (wr : Works V V.omega Raw Names U H S T F p r)
    (gm : V.Map g V.omega U)
    (pad : NativePaddedDcpPrefix V H V.omega V.empty q g a)
    (pref : Rule5FreeInPrefix V Free p q) :
    V.atPair S r g ↔ V.atPair T p a := by
  obtain ⟨c,d,m,cr,_,mn,rfl,rfl,_,sem⟩ := wr
  apply sem _ _ gm pad.1
  intro j jw fj x
  have jq := pref _ ((lift _ _ cr mn _).mpr ⟨jw,fj⟩)
  obtain ⟨y,gy,ay⟩ := pad.2.1 j jq
  have eq := (map_at gm gy).trans (map_at pad.1 ay).symm
  exact ⟨fun h => (eq.symm.trans (map_at gm h)) ▸ (pad.1.2 _ jw).2,
    fun h => (eq.trans (map_at pad.1 h)) ▸ (gm.2 _ jw).2⟩

/-- The original selected token and its actual shorter coded payload.
The internal translation map is chosen independently of the assignment. -/
theorem selected_minus_cut
    {δ W θ Tower β τ Pool EncName namedδ Free L Lq q : V.obj}
    (d : Inaccessible V δ) (lev : levels V δ W)
    (o : V.Ordinal θ) (w : levels V θ Tower)
    (bt : V.mem (V.succ β) (V.succ θ)) (db : V.mem δ β) (td : V.mem τ δ)
    (prod : V.Product Raw Names Codes)
    (finite : FiniteNames V EncName Pool Names)
    (lift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ j,
      V.atPair Free (V.ordered c m) j ↔ V.mem j V.omega ∧ V.atPair F c j)
    (sy : Frame.Syntax V P Raw) (free : RawFree V Raw Var F)
    (book : AddressBook V EncName Var namedδ)
    (gl : ∀ j x, V.atPair Global j x ↔ j = namedδ ∧ x = δ)
    (dec : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    (lo : FrozenGlobal V (V.app Tower β) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy T)
    (hi : FrozenGlobal V (V.app Tower (V.succ β)) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S)
    (full : ∀ p, V.mem p L ↔ V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W τ) τ p)
    (lang : ∀ p, V.mem p Lq ↔ V.mem p L ∧ Rule5FreeInPrefix V Free p q)
    {Tokens Dom Arity Payload Largest Inside Inacc Stretch Elastic u B Bq C h a : V.obj}
    (gm : V.Map h V.omega (V.app Tower (V.succ β)))
    (pad : NativePaddedDcpPrefix V (V.app Tower β) V.omega V.empty q h a)
    (tables : Rule5DcpTables V Tokens δ Codes Dom Arity Payload Free
      Largest Inside Inacc Stretch Elastic)
    (dm : V.Map Dom Tokens δ) (am : V.Map Arity Tokens V.omega)
    (ut : V.mem u Tokens) (ud : V.atPair Dom u τ)
    (qw : V.mem q V.omega) (ua : V.atPair Arity u (V.succ q))
    (payload : ∀ p, V.mem p (V.app Payload u) ↔ V.mem p (V.app B τ) ∧
      Rule5FreeInPrefix V Free p (V.succ q))
    (part : ∀ p, V.mem p (V.app Bq τ) ↔ V.mem p (V.app B τ) ∧ Rule5FreeInPrefix V Free p q)
    (truth : ∀ p, V.mem p (V.app B τ) ↔ V.mem p L ∧ V.atPair S p h)
    (largest : Rule5RegisteredTest V Free q L S h Largest)
    (inside : Rule5RegisteredTest V Free q L S h Inside)
    (lower : typeTruth V Lq T a C) :
    ∃ Relativize, V.Map Relativize Lq Lq ∧
      (∀ p, V.mem p Lq → Works V V.omega Raw Names (V.app Tower (V.succ β)) (V.app Tower β) S T F p (V.app Relativize p)) ∧
    ∃ Short D R A P z M, V.Map D Tokens Short ∧ V.Map R Short δ ∧
      V.Map A Short V.omega ∧ V.Map P Short (V.power Codes) ∧
      V.mem z Short ∧ V.atPair D u z ∧ V.atPair R z τ ∧ V.atPair A z q ∧
      V.atPair P z (V.app Bq τ) ∧
      (∃ p, V.atPair Largest q p ∧ V.mem p (V.app P z)) ∧
      (∃ p, V.atPair Inside q p ∧ V.mem p (V.app P z)) ∧
      MinusCut V Lq Relativize (V.app P z) M ∧ M = C := by
  obtain ⟨J,jm,read⟩ := frozen_map d lev o w bt db td prod finite lift sy free book gl dec lo hi full lang
  refine ⟨J,jm,read,minus_selected_dcp tables dm am ut ud qw ua payload part lang truth
    largest inside jm lower ?_⟩
  intro p pl
  exact ⟨_,(jm.2 _ pl).1,(jm.2 _ pl).2,read_prefix lift (read p pl) gm pad ((lang _).mp pl).2⟩

end IU13B1.RankClock.Rule5.Scope.Minus
