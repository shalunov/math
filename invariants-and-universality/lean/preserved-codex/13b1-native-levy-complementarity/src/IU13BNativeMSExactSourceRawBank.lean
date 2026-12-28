import IU13BNativeMSGroundPreparedBank

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

structure SourceRawBank (M : ZFCModel.{0}) (κ J F d π i q T : M.obj) where
  keys : M.obj
  raw : M.obj
  cmp : M.obj
  pack : M.obj
  labels : M.obj
  measure : M.obj
  dr : M.obj
  db : M.obj
  dp : M.obj
  dy : M.obj
  dn : M.obj
  pair : M.Product M.omega (M.power M.omega) keys
  rm : M.Map raw keys dr
  bm : M.Map cmp keys db
  pm : M.Map pack keys dp
  ym : M.Map labels keys dy
  nm : M.Map measure keys dn
  fields : ∀ k, M.mem k keys →
    StageFieldRead M .labels (M.app pack k) (M.app labels k) ∧
    StageFieldRead M .measure (M.app pack k) (M.app measure k) ∧
    PowerFilter M (M.app labels k) (M.app measure k) ∧
    PowerDecision M (M.app labels k) (M.app measure k) ∧
    CompleteOn M κ (M.app measure k) ∧
    (∀ D, M.mem D (M.app measure k) → M.sub D (M.app labels k)) ∧
    ∃ t X p, M.mem t M.omega ∧ SortedLabelStage M κ J t (M.app raw k) (M.app cmp k)
      X (M.app labels k) p (M.app measure k)
  ready : ∀ j u, M.mem j M.omega → real M u →
    ExactRawCut M F π i q T d M.omega M.one M.empty u j (M.app raw (M.ordered j u)) ∧
    ExactRawOrder M M.omega (M.app raw (M.ordered j u)) (M.app cmp (M.ordered j u)) ∧
    PackStage M κ M.omega J (M.app raw (M.ordered j u)) (M.app cmp (M.ordered j u))
      (M.app pack (M.ordered j u))

theorem actual_numeric_source_raw_bank
    {κ F d π i q T J V : M.obj}
    (ko : M.Ordinal κ) (wk : M.mem M.omega κ)
    (word : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (jm : M.Map J M.omega V)
    (power : ∀ n, M.mem n M.omega → PowerScope M n κ (M.app J n) ∧
      CompleteOn M κ (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n κ) ∧
        PowerFilter M X (M.app J n) ∧ PowerDecision M X (M.app J n)) :
    Nonempty (SourceRawBank M κ J F d π i q T) := by
  obtain ⟨K,A,B,Z,P,Fp,keys,am,bm,pm,ready⟩ :=
    old_full_rejection_label_bank (q := q) (i := i) (T := T) word dm di jm
      (fun j w => by
        obtain ⟨sc,_,inc,X,words,fil,_⟩ := power j w
        exact ⟨sc,inc,X,words,fil⟩)
  have pack k (kk : M.mem k K) :
      PackStage M κ M.omega J (M.app A k) (M.app B k) (M.app Fp k) := by
    obtain ⟨j,u,jw,ur,rfl⟩ := (keys _).mp kk
    exact (ready _ _ jw ur).2.2
  obtain ⟨DY,DN,_,Y,N,_,ym,nm,_,rows⟩ :=
    native_packed_stage_ordinal_power_bank ko wk M.omega_ord jm pm (fun k h => ⟨_,_,pack k h⟩)
      (fun n nw => by
        obtain ⟨sc,co,_,X,x,fi,de⟩ := power n nw
        exact ⟨sc,co,X,fun t => (x t).trans supportMap_iff.symm,fi,de⟩)
  refine ⟨⟨K,A,B,Fp,Y,N,M.power F,M.power Z,P,DY,DN,keys,am,bm,pm,ym,nm,?_,ready⟩⟩
  intro k kk
  obtain ⟨yl,nl,fi,de,co,sc,_⟩ := rows _ kk
  obtain ⟨j,X,Y',p,v,_,_,_,jw,e₀,e₁,e₂,e₃,h⟩ := pack _ kk
  have field (s : StageField) : StageFieldRead M s (M.app Fp k) (s.value j X Y' p v) :=
    ⟨_,_,_,_,_,_,_,_,e₀,e₁,e₂,e₃,rfl⟩
  have eY := stage_field_unique yl (field .labels)
  have eN := stage_field_unique nl (field .measure)
  obtain ⟨scope,_,_,X',x,fil,_⟩ := power _ jw
  have eX : X' = X := M.laws.ext _ _ (fun t => (x t).trans (supportMap_iff.symm.trans (h.1 t).symm))
  refine ⟨yl,nl,fi,de,co,sc,j,X,p,jw,?_⟩
  rw [eY,eN]
  exact ((label_stage_code_exact jw jm (eX ▸ fil) scope).mp h).1

theorem SourceRawBank.read_candidate_cuts {κ J F d π i q T H : M.obj}
    (b : SourceRawBank M κ J F d π i q T)
    (word : words M F) (loc : WeakRawRosterLocality M F d π i q T H)
    (hm : M.Map H M.omega M.omega)
    {j a Q R C D : M.obj} (jw : M.mem j M.omega)
    (pq : PassingWords M F π i q T M.omega M.empty a M.empty M.empty Q)
    (qr : M.Rel Q Q R (KBLtWord M)) (num : NumberCut M Q d j C)
    (ord : OrderCut M R C D) :
    ∃ u, M.sub u (M.app H j) ∧ same M (M.app H j) a u ∧
      C = M.app b.raw (M.ordered j u) ∧ D = M.app b.cmp (M.ordered j u) ∧
      PackStage M κ M.omega J (M.app b.raw (M.ordered j u)) (M.app b.cmp (M.ordered j u))
        (M.app b.pack (M.ordered j u)) := by
  obtain ⟨u,pre⟩ := M.cut (M.app H j) (M.env a) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  change ExactBitPrefix M (M.app H j) a u at pre
  have us : M.sub u (M.app H j) := fun x h => ((pre _).mp h).1
  have eq : same M (M.app H j) a u := fun x h =>
    ⟨fun p => (pre _).mpr ⟨h,p⟩,fun v => ((pre _).mp v).2⟩
  have ur : real M u := (M.laws.power_spec _ _).mpr
    (fun x h => M.omega_ord.1 _ (hm.2 _ jw).1 _ (us _ h))
  obtain ⟨cut,order,pk⟩ := b.ready _ _ jw ur
  obtain ⟨Q',R',pa,rr,n',o'⟩ := native_literal_prepared_raw_row word loc jw (fun x h => (eq _ h).symm) cut order
  have qeq : Q = Q' := M.laws.ext _ _ (fun t => (pq t).trans (pa t).symm)
  subst Q'
  have cEq : C = M.app b.raw (M.ordered j u) := M.laws.ext _ _ (fun t => (num t).trans (n' t).symm)
  have dEq : D = M.app b.cmp (M.ordered j u) := by
    apply M.laws.ext
    intro t
    rw [ord,o']
    constructor
    · rintro ⟨x,y,xa,ya,h,rxy⟩
      exact ⟨x,y,cEq ▸ xa,cEq ▸ ya,h,(rr.2 _ _ ((num _).mp xa).1 ((num _).mp ya).1).mpr
        ((qr.2 _ _ ((num _).mp xa).1 ((num _).mp ya).1).mp rxy)⟩
    · rintro ⟨x,y,xa,ya,h,rxy⟩
      exact ⟨x,y,cEq.symm ▸ xa,cEq.symm ▸ ya,h,(qr.2 _ _ ((n' _).mp xa).1 ((n' _).mp ya).1).mpr
        ((rr.2 _ _ ((n' _).mp xa).1 ((n' _).mp ya).1).mp rxy)⟩
  exact ⟨u,us,eq,cEq,dEq,pk⟩

end IU13B1.NativeProjection
