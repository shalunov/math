import IU13BNativeMSGroundRetainedSource
import IU13BNativeMSNumericForwardAssembly
import IU13BNativeMSIndexedFactors
import IU13BNativeMSOriginalReceivingEdges

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_original_rank_bank_from_prepared
    {κ J F d π i q T H θ Ω Keys Idx Key A B Y N H' CY CN CH
      Edges Lo Hi P Codes Factor CP CF : M.obj}
    (basis : SourceRawBank M κ J F d π i q T)
    (im : M.Map Idx M.omega Keys) (ym : M.Map Y Keys CY)
    (nm : M.Map N Keys CN) (om : M.Map H' Keys CH)
    (shape : ∀ s, M.mem s Keys ↔ WeakKeyEligible M H s M.omega)
    (raw : ∀ s j n z a, M.mem s Keys → WeakStageKey M s j n z a →
      NativeWeakRawRow M F d π i q T j a (M.app A s) (M.app B s))
    (prep : ∀ s, M.mem s Keys → PreparedRawKey M H s (M.app Key s) ∧
      M.app Y s = M.app basis.labels (M.app Key s) ∧
      M.app N s = M.app basis.measure (M.app Key s))
    (stage : ∀ s, M.mem s Keys → ∃ j X p, M.mem j M.omega ∧
      SortedLabelStage M κ J j (M.app A s) (M.app B s) X (M.app Y s) p (M.app N s))
    (sc : ∀ s a, M.mem s Keys → M.mem a (M.app N s) → M.sub a (M.app Y s))
    (co : ∀ s, M.mem s Keys → CompleteOn M κ (M.app N s))
    (op : ∀ s, M.mem s Keys → NativeOrdinalPowerPack M (M.app Y s) (M.app N s) θ (M.app H' s))
    (bound : ∀ s t, M.mem s Keys → OrdPackFieldRead M .orderType (M.app H' s) t → M.sub t Ω)
    (lo : M.Map Lo Edges Keys) (hi : M.Map Hi Edges Keys)
    (pm : M.Map P Edges CP) (fm : M.Map Factor Edges CF)
    (es : ∀ e, M.mem e Edges → e = M.ordered (M.app Lo e) (M.app Hi e) ∧
      NativeWeakRestriction M (M.app Y (M.app Hi e)) (M.app Y (M.app Lo e))
        (M.app N (M.app Hi e)) (M.app N (M.app Lo e)) (M.app P e) ∧
      NativeFactorEdgeRead M Lo Hi Y H' P e (M.app Codes e) ∧
      NativeIndexedOrdinalFactor M (M.app Codes e) (M.app Factor e))
    (earlier : ∀ s t, M.mem (M.ordered s t) Edges ↔
      M.mem s Keys ∧ M.mem t Keys ∧ EarlierWeakCandidate M s t) :
    ∃ (b : WeakRankBankOnOriginal M κ J F d π i q T H θ Ω) (DPnum DEnum Pnum WH : M.obj),
      b.orig = basis ∧ b.keys = Keys ∧ b.numeral = Idx ∧ b.rawKey = Key ∧
      b.label = Y ∧ b.mass = N ∧ b.op = H' ∧ b.raw = A ∧ b.ord = B ∧
      M.Map b.height M.omega WH ∧ M.Map Pnum DPnum CP ∧ M.Map b.edge DEnum CF ∧
      (∀ j k, M.mem j M.omega → M.mem k M.omega →
        EarlierWeakCandidate M (M.app b.numeral j) (M.app b.numeral k) →
        M.mem (M.ordered j k) DPnum ∧ M.mem (M.ordered j k) DEnum) ∧
      ∀ j k, M.mem (M.ordered j k) DPnum → M.mem (M.ordered j k) DEnum →
        ∀ D T L D' T' L',
        M.app b.op (M.app b.numeral j) = M.ordered D (M.ordered T L) →
        M.app b.op (M.app b.numeral k) = M.ordered D' (M.ordered T' L') →
        let p := M.app Pnum (M.ordered j k)
        let x := M.app b.label (M.app b.numeral k)
        M.Map p x (M.app b.label (M.app b.numeral j)) ∧
        (∀ h, M.mem h x → M.sub (M.app p h) h) ∧
        MeasuresBy M x (M.app b.label (M.app b.numeral j))
          (M.app b.mass (M.app b.numeral k)) (M.app b.mass (M.app b.numeral j)) p ∧
        NativeOrdinalFactorRecord M x T T' L L' p (M.app b.edge (M.ordered j k)) := by
  have ops s (ss : M.mem s Keys) : ∃ F T L q, q = M.ordered T L ∧ M.app H' s = M.ordered F q := by
    obtain ⟨F,T,L,q,h,e,_⟩ := op s ss
    exact ⟨F,T,L,q,h,e⟩
  obtain ⟨D,W,OH,NE,Packed, hM, fM, height, factors, code⟩ :=
    native_actual_numeral_packed_tree (π := π) (Ω := Ω) im om fm ops
  obtain ⟨DPnum,PP,pMap,pScope,pRead⟩ := native_actual_numeral_factor_graph im pm
  let b : WeakRankBankOnOriginal M κ J F d π i q T H θ Ω := {
    orig := basis, keys := Keys, numeral := Idx, rawKey := Key, raw := A, ord := B,
    label := Y, mass := N, op := H', dl := CY, dn := CN, dop := CH,
    height := OH, edge := NE, tree := Packed, keyMap := im, labelMap := ym,
    measureMap := nm, packMap := om, shape := shape, rawRead := raw, prepared := prep,
    stage := stage, scope := sc, complete := co, ordinalPack := op,
    rankScope := by
      intro s F T L ss rec
      have e := native_ordinal_power_pack_unique (fun A h => sc _ A ss h)
        (op _ ss) (show NativeOrdinalPowerPack M (M.app Y s) (M.app N s) θ
          (M.ordered F (M.ordered T L)) from ⟨_,_,_,_,rfl,rfl,rec⟩)
      exact bound _ _ ss ⟨F,T,L,_,rfl,e,rfl⟩
    heights := by
      intro n s A F T L a h e
      have p := ((height _ _).mp h).2
      rw [map_at im a] at p
      exact ord_pack_field_unique p ⟨F,T,L,_,rfl,e,rfl⟩
    factors := by
      intro a b s t e f D T L D' T' L' ais bit ee ef h h'
      subst e
      have f' := ((factors _ _ _).mp ef).2.2
      rw [map_at im ais,map_at im bit] at f'
      have zI := (pair_domain fm f').1
      obtain ⟨e,r,read,fact⟩ := es _ zI
      obtain ⟨ls,ht⟩ := ordered_inj (M := M) e
      have orig := native_ordinal_edge_reads_original_record lo hi ym om pm read fact
        ((congrArg (M.app H') ls).symm.trans h) ((congrArg (M.app H') ht).symm.trans h')
      rw [←ls,←ht] at r
      rw [←ht] at orig
      exact ⟨((earlier _ _).mp zI).2.2,_,r.1,(fun g h => r.2.1 _ _ (r.1.2 _ h).2),r.2.2,(map_at fm f') ▸ orig⟩
    code := code
  }
  refine ⟨b,DPnum,D,PP,W,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hM,pMap,fM,?_,?_⟩
  · intro j k jw kw h
    have ee : M.mem (M.ordered (M.app Idx j) (M.app Idx k)) Edges :=
      (earlier _ _).mpr ⟨(im.2 _ jw).1,(im.2 _ kw).1,h⟩
    have q := (factors _ _ _).mpr ⟨jw,kw,(fm.2 _ ee).2⟩
    have xd := (pair_domain fM q).1
    exact ⟨(pScope _ _).mpr ⟨jw,kw,ee⟩,xd⟩
  · intro j k pj ek F T L F' T' L' h h'
    obtain ⟨jw,kw,oldEdge⟩ := (pScope _ _).mp pj
    have pp := map_at pm ((pRead _ _ _).mp (pMap.2 _ pj).2).2.2
    have ff := map_at fm ((factors _ _ _).mp (fM.2 _ ek).2).2.2
    obtain ⟨eq,raw,read,idxF⟩ := es _ oldEdge
    obtain ⟨lo',hi'⟩ := ordered_inj (M := M) eq
    have r := native_ordinal_edge_reads_original_record lo hi ym om pm read idxF
      ((congrArg (M.app H') lo').symm.trans h) ((congrArg (M.app H') hi').symm.trans h')
    rw [←lo',←hi',pp] at raw
    rw [←hi',pp,ff] at r
    exact ⟨raw.1,(fun g h => raw.2.1 _ _ (raw.1.2 _ h).2),raw.2.2,r⟩

end IU13B1.NativeProjection
