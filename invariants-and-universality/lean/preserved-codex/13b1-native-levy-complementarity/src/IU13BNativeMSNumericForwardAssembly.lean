import IU13BNativeMSExactSourceRawBank
import IU13BNativeMSActualLegalRankStock
import IU13BNativeMSRetainedGameFail
import IU13BNativeMSActualForwardActive

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

structure WeakRankBankOnOriginal (M : ZFCModel.{0}) (κ J F d π i q T H θ Ω : M.obj) where
  orig : SourceRawBank M κ J F d π i q T
  keys : M.obj
  numeral : M.obj
  rawKey : M.obj
  raw : M.obj
  ord : M.obj
  label : M.obj
  mass : M.obj
  op : M.obj
  dl : M.obj
  dn : M.obj
  dop : M.obj
  height : M.obj
  edge : M.obj
  tree : M.obj
  keyMap : M.Map numeral M.omega keys
  labelMap : M.Map label keys dl
  measureMap : M.Map mass keys dn
  packMap : M.Map op keys dop
  shape : ∀ s, M.mem s keys ↔ WeakKeyEligible M H s M.omega
  rawRead : ∀ s j n z a, M.mem s keys → WeakStageKey M s j n z a →
    NativeWeakRawRow M F d π i q T j a (M.app raw s) (M.app ord s)
  prepared : ∀ s, M.mem s keys →
    PreparedRawKey M H s (M.app rawKey s) ∧
    M.app label s = M.app orig.labels (M.app rawKey s) ∧
    M.app mass s = M.app orig.measure (M.app rawKey s)
  stage : ∀ s, M.mem s keys →
    ∃ j X p, M.mem j M.omega ∧
      SortedLabelStage M κ J j (M.app raw s) (M.app ord s) X (M.app label s) p (M.app mass s)
  scope : ∀ s a, M.mem s keys → M.mem a (M.app mass s) → M.sub a (M.app label s)
  complete : ∀ s, M.mem s keys → CompleteOn M κ (M.app mass s)
  ordinalPack : ∀ s, M.mem s keys →
    NativeOrdinalPowerPack M (M.app label s) (M.app mass s) θ (M.app op s)
  rankScope : ∀ s D T L, M.mem s keys →
    NativeOrdinalPowerRecord M (M.app label s) (M.app mass s) θ D T L →
    M.sub T Ω
  heights : ∀ t s A D T L, M.atPair numeral t s → M.atPair height t A →
    M.app op s = M.ordered D (M.ordered T L) → A = T
  factors : ∀ a b s t e f D T L D' T' L', M.atPair numeral a s → M.atPair numeral b t →
    e = M.ordered a b → M.atPair edge e f →
    M.app op s = M.ordered D (M.ordered T L) → M.app op t = M.ordered D' (M.ordered T' L') →
    EarlierWeakCandidate M s t ∧ ∃ p,
      M.Map p (M.app label t) (M.app label s) ∧
      (∀ g, M.mem g (M.app label t) → M.sub (M.app p g) g) ∧
      MeasuresBy M (M.app label t) (M.app label s) (M.app mass t) (M.app mass s) p ∧
      NativeOrdinalFactorRecord M (M.app label t) T T' L L' p f
  code : WeakPackedCode M π numeral height edge Ω tree

theorem actual_original_game_failure_projects_weak_tree
    {κ U V J H F d π i q q₀ S T A I₀ z₀ B D₀ L K x l r θ Ω : M.obj}
    (mk : Measurable M κ) (hU : Ultra M κ U) (nu : NormalMeasure M κ U)
    (ok : M.Ordinal κ) (inf : M.InfiniteCard κ) (wk : M.mem M.omega κ)
    (θord : M.Ordinal θ) (θ0 : M.mem M.empty θ) (Ω0 : M.mem M.empty Ω)
    (unif : ¬M.AtMost θ κ)
    (jm : M.Map J M.omega V)
    (start : M.app J M.empty = M.singleton (M.singleton M.empty))
    (step : ∀ n, M.mem n M.omega → ∃ X,
      (∀ t, M.mem t X ↔ M.Map t (M.succ n) κ) ∧
      FiniteSuccSpec M n U (M.app J n) X (M.app J (M.succ n)))
    (power : ∀ n, M.mem n M.omega → PowerScope M n κ (M.app J n) ∧
      CompleteOn M κ (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n κ) ∧
        PowerFilter M X (M.app J n) ∧ PowerDecision M X (M.app J n))
    (word : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (grid : Grid M π) (iw : M.mem i M.omega) (pair : Pairing M q)
    (book : Codebook M A I₀ z₀ B D₀) (root : M.mem x A)
    (numeric : ∀ a b, real M a → M.Map b M.omega M.omega →
      (NumericFrozenTest M q₀ S false a b ↔ FrozenTest M A I₀ z₀ B D₀ L K x false a b))
    (table : ∀ n u s, M.mem n M.omega → M.sub u n → M.Map s n M.omega →
      (M.atPair T (M.ordered n u) s ↔
        NORPrefix M M.omega A L K I₀ z₀ B D₀ n u s ∧ SignedPrefix M I₀ z₀ x s false))
    (hm : M.Map H M.omega M.omega) (loc : WeakRawRosterLocality M F d π i q T H)
    (bank : WeakRankBankOnOriginal M κ J F d π i q T H θ Ω)
    (no : ¬NumericGame M π i q₀ S l r) :
    PackedGameBranch M Ω bank.tree l r := by
  let b := bank.orig
  have br := fun n a Q R C D jw pq r u v => b.read_candidate_cuts word loc hm
    (j := n) (a := a) (Q := Q) (R := R) (C := C) (D := D) jw pq r u v
  obtain ⟨I,Q,JF,CF,VY,VN,FY,FN,DS,W,D,C,inputs,qm,fm,_,_,dm',cm,raw,cf,view,tests,global⟩ :=
    actual_numeric_game_failure_retains_raw_rows_and_tests mk hU nu ok wk jm start step power word dm di
      grid iw pair book root numeric table b.pair hm b.ym b.nm
      (fun s ss => by
        obtain ⟨yl,nl,fi,_,co,sc,_⟩ := b.fields _ ss
        exact ⟨yl,nl,fi,co,sc⟩) br no
  have fwords z a j (za : M.mem (M.ordered z a) I) (jw : M.mem j M.omega) :
      ∃ u, ExactBitPrefix M (M.app H j) a u ∧ M.app (M.app CF (M.ordered z a)) j = M.ordered j u := by
    obtain ⟨u,p,e,_,_⟩ := view z a j za jw
    exact ⟨u,p,e⟩
  have dMap t d (tt : M.mem t I) (td : M.atPair D t d) : M.Map d M.omega W :=
    (map_at dm' td) ▸ supportMap_iff.mp (tests _ tt).1
  have streams a := actual_original_prefix_stream_restrictions (a := a)
    mk hU nu jm start step power word dm di grid pair b.pair hm b.ym b.nm cm
    (fun s ss => ⟨(b.fields _ ss).1,(b.fields _ ss).2.1⟩) br
  obtain ⟨Active,Y,N,VC,Legal,ym,nm,lm,as,shape,read,legal⟩ :=
    actual_active_candidate_legal_original_bank ok wk hm bank.shape bank.labelMap bank.measureMap
      bank.prepared fm cf fwords dMap global
      (fun s ss => (b.fields _ ss).2.2.1) (fun s ss => (b.fields _ ss).2.2.2.2.1)
      (fun s x ss h => (b.fields _ ss).2.2.2.2.2.1 _ h) streams
  have amap : M.sub Active bank.keys := fun s ss => ((as _).mp ss).1
  have acquire z a (zr : real M z) (ar : real M a) (h : Inputs M π l r z a) : M.mem (M.ordered z a) I := (inputs (M.ordered z a)).mpr ⟨z,a,zr,ar,rfl,h⟩
  obtain ⟨Urank,RelRank,card,rread,r,well⟩ :=
    actual_legal_raw_rank_stock_at_most_original_kappa ok inf wk grid word dm di hm loc acquire
      raw
      ym lm shape legal
      (fun s h => by
        obtain ⟨j,X,p,jw,pkg⟩ := bank.stage _ (amap _ h)
        exact ⟨j,X,p,jw,(read _ h).1.symm ▸ (read _ h).2.symm ▸ pkg⟩)
      (fun s j n z a h k => bank.rawRead _ _ _ _ _ (amap _ h) k) dm' tests
  obtain ⟨OP,om,os⟩ := restrict_map bank.packMap amap
  have opRead s (ss : M.mem s Active) : M.app OP s = M.app bank.op s :=
    (map_at bank.packMap (os _ (om.2 _ ss).2)).symm
  apply actual_active_weak_rank_projects ok wk θord θ0 Ω0
    (fun x => unif (IU16410.ZFCModel.trans x card)) well bank.keyMap om ym lm rread r
  · intro s ss
    obtain ⟨j,n,z,a,key,_,_⟩ := shape _ ss
    exact (legal _ _ _ _ _ ss key).1
  · intro s a ss h
    rw [(read _ ss).1]
    exact bank.scope _ _ (amap _ ss) ((read _ ss).2 ▸ h)
  · intro s ss
    rw [(read _ ss).2]
    exact bank.complete _ (amap _ ss)
  · intro s ss
    rw [(read _ ss).1,(read _ ss).2,opRead _ ss]
    exact bank.ordinalPack _ (amap _ ss)
  · intro s D T L ss h
    rw [(read _ ss).1,(read _ ss).2] at h
    exact bank.rankScope _ _ _ _ (amap _ ss) h
  · intro s h active
    exact (as _).mpr ⟨h,active⟩
  · intro a s A D T L k sm h eq
    exact bank.heights _ _ _ _ _ _ k h ((opRead _ sm).symm.trans eq)
  · intro a b s t e f D T L D' T' L' ka kb ss tt ee ef h h'
    obtain ⟨earlier,p,pm,pr,ms,fo⟩ := bank.factors _ _ _ _ _ _ _ _ _ _ _ _ ka kb ee ef
      ((opRead _ ss).symm.trans h) ((opRead _ tt).symm.trans h')
    exact ⟨earlier,p,(read _ ss).1.symm ▸ (read _ tt).1.symm ▸ pm,
      (read _ tt).1.symm ▸ pr,(read _ ss).1.symm ▸ (read _ tt).1.symm ▸
        (read _ ss).2.symm ▸ (read _ tt).2.symm ▸ ms,(read _ tt).1.symm ▸ fo⟩
  · exact bank.code

end IU13B1.NativeProjection
