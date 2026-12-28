import IU13BNativeMSPreparedSourceMaps
import IU13BNativeMSPreparedKeyMap
import IU13BNativeMSPreparedRawRows
import IU13BNativeMSPackedOrdinalBank
import IU13BNativeMSStageOrdinalFactors
import IU13BNativeMSCompatibleEdges

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_ground_weak_bank_retaining_raw_source
    {κ θ J V H F d π i q T : M.obj}
    (ok : M.Ordinal κ) (wk : M.mem M.omega κ) (θord : M.Ordinal θ)
    (word : words M F) (b : SourceRawBank M κ J F d π i q T)
    (hm : M.Map H M.omega M.omega) (loc : WeakRawRosterLocality M F d π i q T H)
    (jm : M.Map J M.omega V)
    (powers : ∀ n, M.mem n M.omega → PowerScope M n κ (M.app J n) ∧
      CompleteOn M κ (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n κ) ∧
        PowerFilter M X (M.app J n) ∧ PowerDecision M X (M.app J n))
    (coh : ∀ n, M.mem n M.omega → CoherentAt M M.omega κ J n) :
    ∃ ERaw EOrd OP QBase KeyIndex KeyMap A B Pack DY DN DH Y N OPowers
      Edges Lo Hi WP P QEdge Codes VF Factors,
      M.AtMost QBase M.omega ∧ M.Map KeyIndex M.omega QBase ∧ M.Onto KeyIndex M.omega QBase ∧
      (∀ s, M.mem s QBase ↔ WeakKeyEligible M H s M.omega) ∧
      M.Map KeyMap QBase b.keys ∧ M.Map A QBase ERaw ∧ M.Map B QBase EOrd ∧ M.Map Pack QBase OP ∧
      M.Map Y QBase DY ∧ M.Map N QBase DN ∧ M.Map OPowers QBase DH ∧
      (∀ s, M.mem s QBase → PreparedRawKey M H s (M.app KeyMap s)) ∧
      (∀ s, M.mem s QBase →
        M.app A s = M.app b.raw (M.app KeyMap s) ∧
        M.app B s = M.app b.cmp (M.app KeyMap s) ∧
        M.app Pack s = M.app b.pack (M.app KeyMap s) ∧
        M.app Y s = M.app b.labels (M.app KeyMap s) ∧
        M.app N s = M.app b.measure (M.app KeyMap s)) ∧
      (∀ s j n z a, M.mem s QBase → WeakStageKey M s j n z a →
        NativeWeakRawRow M F d π i q T j a (M.app A s) (M.app B s)) ∧
      (∀ s, M.mem s QBase →
        PackStage M κ M.omega J (M.app A s) (M.app B s) (M.app Pack s) ∧
        StageFieldRead M .labels (M.app Pack s) (M.app Y s) ∧
        StageFieldRead M .measure (M.app Pack s) (M.app N s) ∧
        PowerFilter M (M.app Y s) (M.app N s) ∧ PowerDecision M (M.app Y s) (M.app N s) ∧
        CompleteOn M κ (M.app N s) ∧
        (∀ D, M.mem D (M.app N s) → M.sub D (M.app Y s)) ∧
        NativeOrdinalPowerPack M (M.app Y s) (M.app N s) θ (M.app OPowers s)) ∧
      M.Map Lo Edges QBase ∧ M.Map Hi Edges QBase ∧ M.Map P Edges WP ∧
      M.Map Codes Edges QEdge ∧ M.Map Factors Edges VF ∧
      (∀ s t, M.mem (M.ordered s t) Edges ↔ M.mem s QBase ∧ M.mem t QBase ∧ EarlierWeakCandidate M s t) ∧
      ∀ e, M.mem e Edges → e = M.ordered (M.app Lo e) (M.app Hi e) ∧
        NativeWeakRestriction M (M.app Y (M.app Hi e)) (M.app Y (M.app Lo e))
          (M.app N (M.app Hi e)) (M.app N (M.app Lo e)) (M.app P e) ∧
        NativeFactorEdgeRead M Lo Hi Y OPowers P e (M.app Codes e) ∧
        NativeIndexedOrdinalFactor M (M.app Codes e) (M.app Factors e) := by
  have basePow n (nw : M.mem n M.omega) :
      PowerScope M n κ (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n κ) ∧ PowerFilter M X (M.app J n) := by
    obtain ⟨s,_,l,X,x,f,_⟩ := powers _ nw
    exact ⟨s,l,X,x,f⟩
  obtain ⟨QBase,Idx,small,IdxMap,IdxOnto,eligible⟩ := actual_eligible_stage_enumeration hm
  obtain ⟨Key,A,B,Pack,KeyMap,am,bm,pm,mapKey,ret,raw,pack⟩ :=
    actual_prepared_key_retains_source_maps word loc hm (fun s h => (eligible _).mp h)
      b.pair b.rm b.bm b.pm b.ready
  obtain ⟨DY,DN,DH,Y,N,H',ym,nm,hMap,computed⟩ :=
    native_packed_stage_ordinal_power_bank ok wk θord jm pm (fun s ss => ⟨_,_,pack _ ss⟩)
      (fun n nw => by
        obtain ⟨sc,co,_,X,x,f,dc⟩ := powers _ nw
        exact ⟨sc,co,X,fun t => (x t).trans supportMap_iff.symm,f,dc⟩)
  have stage s (ss : M.mem s QBase) : ∃ k X p, M.mem k M.omega ∧
      SortedLabelStage M κ J k (M.app A s) (M.app B s) X (M.app Y s) p (M.app N s) := by
    obtain ⟨k,X,Y₀,p,ν,_,_,_,kw,e₀,e₁,e₂,e₃,df⟩ := pack _ ss
    have hit (x : StageField) : StageFieldRead M x (M.app Pack s) (x.value k X Y₀ p ν) :=
      ⟨_,_,_,_,_,_,_,_,e₀,e₁,e₂,e₃,rfl⟩
    have yy : M.app Y s = Y₀ := stage_field_unique (computed _ ss).1 (hit .labels)
    have nn : M.app N s = ν := stage_field_unique (computed _ ss).2.1 (hit .measure)
    obtain ⟨sc,_,X',r,f⟩ := basePow _ kw
    have eqX : X' = X := M.laws.ext _ _ (fun t => (r t).trans (supportMap_iff.symm.trans (df.1 t).symm))
    exact ⟨k,X,p,kw,yy.symm ▸ nn.symm ▸ ((label_stage_code_exact kw jm (eqX ▸ f) sc).mp df).1⟩
  have activeKeys s (ss : M.mem s QBase) :
      ∃ j n z a, WeakStageKey M s j n z a ∧ M.mem j M.omega ∧ M.mem n M.omega ∧ M.sub (M.app H j) n := by
    obtain ⟨j,n,z,a,key,jw,nw,_,_,_,all⟩ := (eligible _).mp ss
    obtain ⟨m,h,sub⟩ := all _ (.inr rfl)
    exact ⟨j,n,z,a,key,jw,nw,(map_at hm h).symm ▸ sub⟩
  obtain ⟨Edges,Lo,Hi,WP,P,lo,hi,pMap,edges,eRead⟩ :=
    native_compatible_weak_edge_projection_roster jm ym nm loc activeKeys raw stage coh
  obtain ⟨QEdge,Codes,VF,Factors,cMap,fMap,fRead⟩ :=
    native_ordinal_factors_of_stage_maps lo hi ym nm hMap pMap
      (fun s ss => (computed _ ss).2.2.2.2.2.2) (fun s ss => (computed _ ss).2.2.1)
      (fun s ss => (computed _ ss).2.2.2.2.2.1)
      (fun e ee => ⟨(eRead _ ee).2.1,(eRead _ ee).2.2.2⟩)
  have exactRows s (ss : M.mem s QBase) :
      M.app A s = M.app b.raw (M.app Key s) ∧ M.app B s = M.app b.cmp (M.app Key s) ∧
      M.app Pack s = M.app b.pack (M.app Key s) ∧
      M.app Y s = M.app b.labels (M.app Key s) ∧ M.app N s = M.app b.measure (M.app Key s) := by
    obtain ⟨aa,bb,pp⟩ := ret _ ss
    have h := b.fields _ (KeyMap.2 _ ss).1
    exact ⟨aa,bb,pp,stage_field_unique (computed _ ss).1 (pp.symm ▸ h.1),
      stage_field_unique (computed _ ss).2.1 (pp.symm ▸ h.2.1)⟩
  exact ⟨b.dr,b.db,b.dp,QBase,Idx,Key,A,B,Pack,DY,DN,DH,Y,N,H',
    Edges,Lo,Hi,WP,P,QEdge,Codes,VF,Factors,small,IdxMap,IdxOnto,eligible,KeyMap,am,bm,pm,ym,nm,hMap,
    mapKey,exactRows,raw,(fun s ss => ⟨pack _ ss,computed _ ss⟩),lo,hi,pMap,cMap,fMap,edges,
    fun e ee => ⟨(eRead _ ee).1,(eRead _ ee).2,fRead _ ee⟩⟩

end IU13B1.NativeProjection
