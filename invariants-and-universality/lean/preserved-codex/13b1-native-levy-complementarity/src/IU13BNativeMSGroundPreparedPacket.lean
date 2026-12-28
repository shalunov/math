import IU13BNativeMSGroundRetainedSource

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

structure OriginalPreparedWeakPacket (M : ZFCModel.{0}) (κ J F d π i q T H θ : M.obj) where
  b : SourceRawBank M κ J F d π i q T
  keys : M.obj
  idx : M.obj
  key : M.obj
  raw : M.obj
  ord : M.obj
  package : M.obj
  yl : M.obj
  nu : M.obj
  ordPower : M.obj
  dy : M.obj
  dn : M.obj
  doP : M.obj
  edges : M.obj
  lo : M.obj
  hi : M.obj
  maps : M.obj
  readCode : M.obj
  factor : M.obj
  mapType : M.obj
  factType : M.obj
  idxMap : M.Map idx M.omega keys
  onto : M.Onto idx M.omega keys
  keyMap : M.Map key keys b.keys
  rawMap : M.Map raw keys b.dr
  ordMap : M.Map ord keys b.db
  YMap : M.Map yl keys dy
  NMap : M.Map nu keys dn
  OPMap : M.Map ordPower keys doP
  LoMap : M.Map lo edges keys
  HiMap : M.Map hi edges keys
  PMap : M.Map maps edges mapType
  FMap : M.Map factor edges factType
  eligible : ∀ s, M.mem s keys ↔ WeakKeyEligible M H s M.omega
  actual : ∀ s, M.mem s keys →
    PreparedRawKey M H s (M.app key s) ∧
    M.app raw s = M.app b.raw (M.app key s) ∧ M.app ord s = M.app b.cmp (M.app key s) ∧
    M.app yl s = M.app b.labels (M.app key s) ∧ M.app nu s = M.app b.measure (M.app key s)
  rawRead : ∀ s j n z a, M.mem s keys → WeakStageKey M s j n z a →
    NativeWeakRawRow M F d π i q T j a (M.app raw s) (M.app ord s)
  typed : ∀ s, M.mem s keys → NativeOrdinalPowerPack M (M.app yl s) (M.app nu s) θ (M.app ordPower s)
  edgeShape : ∀ s t, M.mem (M.ordered s t) edges ↔
    M.mem s keys ∧ M.mem t keys ∧ EarlierWeakCandidate M s t
  edgeRead : ∀ e, M.mem e edges → e = M.ordered (M.app lo e) (M.app hi e) ∧
    NativeWeakRestriction M (M.app yl (M.app hi e)) (M.app yl (M.app lo e))
      (M.app nu (M.app hi e)) (M.app nu (M.app lo e)) (M.app maps e) ∧
    NativeFactorEdgeRead M lo hi yl ordPower maps e (M.app readCode e) ∧
    NativeIndexedOrdinalFactor M (M.app readCode e) (M.app factor e)

theorem actual_prepare_original_weak_packet
    {κ θ J V H F d π i q T : M.obj}
    (ok : M.Ordinal κ) (wk : M.mem M.omega κ) (θord : M.Ordinal θ)
    (word : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (hm : M.Map H M.omega M.omega) (loc : WeakRawRosterLocality M F d π i q T H)
    (jm : M.Map J M.omega V)
    (powers : ∀ n, M.mem n M.omega → PowerScope M n κ (M.app J n) ∧
      CompleteOn M κ (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n κ) ∧
        PowerFilter M X (M.app J n) ∧ PowerDecision M X (M.app J n))
    (coh : ∀ n, M.mem n M.omega → CoherentAt M M.omega κ J n) :
    Nonempty (OriginalPreparedWeakPacket M κ J F d π i q T H θ) := by
  obtain ⟨b⟩ := actual_numeric_source_raw_bank (q := q) (i := i) (T := T) ok wk word dm di jm powers
  obtain ⟨Ar,Br,Pr,K,I,Km,A,B,Pack,DY,DN,DH,Y,N,OP,E,Lo,Hi,PType,P,CType,C,FType,Fx,
    _,im,on,eligible,km,ar,br,pm,ym,nm,om,rawKey,eqs,raw,typed,lo,hi,ph,ch,fh,edges,eret⟩ :=
    actual_ground_weak_bank_retaining_raw_source ok wk θord word b hm loc jm powers coh
  have am' : M.Map A K b.dr := by
    refine ⟨ar.1,fun s ss => ⟨?_,(ar.2 _ ss).2⟩⟩
    rw [(eqs _ ss).1]
    exact (b.rm.2 _ (km.2 _ ss).1).1
  have bm' : M.Map B K b.db := by
    refine ⟨br.1,fun s ss => ⟨?_,(br.2 _ ss).2⟩⟩
    rw [(eqs _ ss).2.1]
    exact (b.bm.2 _ (km.2 _ ss).1).1
  exact ⟨⟨b,K,I,Km,A,B,Pack,Y,N,OP,DY,DN,DH,E,Lo,Hi,P,C,Fx,PType,FType,
    im,on,km,am',bm',ym,nm,om,lo,hi,ph,fh,eligible,
    (fun s ss => ⟨rawKey _ ss,(eqs _ ss).1,(eqs _ ss).2.1,
       (eqs _ ss).2.2.2.1,(eqs _ ss).2.2.2.2⟩),
    raw,(fun s ss => (typed _ ss).2.2.2.2.2.2.2),edges,eret⟩⟩

end IU13B1.NativeProjection
