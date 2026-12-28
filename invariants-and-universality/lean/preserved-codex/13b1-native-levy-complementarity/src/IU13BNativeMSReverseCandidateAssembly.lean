import IU13BNativeMSNumericForwardAssembly
import IU13BNativeMSAdjacentWitnessEdges
import IU13BNativeMSPackedReverse
import IU13BNativeMSIndexedOrdinalFields
set_option autoImplicit false

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_old_accepted_tower_excludes_original_weak_branch
    {κ θ Ω J F d π i q T H l r z a Q Y N CY W I IE VP VE Pi JF
      VS VO VX VPL S O X PLabel Lg f : M.obj}
    (b : WeakRankBankOnOriginal M κ J F d π i q T H θ Ω)
    (grid : Grid M π) (inp : Inputs M π l r z a)
    (hm : M.Map H M.omega M.omega)
    (on : M.Onto b.numeral M.omega b.keys)
    (prj : M.Map Pi I VP) (edge : M.Map b.edge IE VE)
    (present : ∀ j k, M.mem j M.omega → M.mem k M.omega →
      EarlierWeakCandidate M (M.app b.numeral j) (M.app b.numeral k) →
      M.mem (M.ordered j k) I ∧ M.mem (M.ordered j k) IE)
    (prLink : ∀ j k, M.mem (M.ordered j k) I → M.mem (M.ordered j k) IE →
      ∀ D T L D' T' L',
      M.app b.op (M.app b.numeral j) = M.ordered D (M.ordered T L) →
      M.app b.op (M.app b.numeral k) = M.ordered D' (M.ordered T' L') →
      let p := M.app Pi (M.ordered j k)
      let x := M.app b.label (M.app b.numeral k)
      M.Map p x (M.app b.label (M.app b.numeral j)) ∧
      (∀ h, M.mem h x → M.sub (M.app p h) h) ∧
      MeasuresBy M x (M.app b.label (M.app b.numeral j))
        (M.app b.mass (M.app b.numeral k)) (M.app b.mass (M.app b.numeral j)) p ∧
      NativeOrdinalFactorRecord M x T T' L L' p (M.app b.edge (M.ordered j k)))
    (ht : M.Map b.height M.omega JF)
    (wm : M.Map W M.omega M.omega)
    (winc : ∀ j, M.mem j M.omega → M.mem (M.app W j) (M.app W (M.succ j)))
    (width : ∀ j, M.mem j M.omega → M.mem j (M.app W j) ∧ AllEarlierWindows M H j (M.app W j))
    (ym : M.Map Y M.omega CY) (fRead : ∀ j, M.mem j M.omega →
      ∃ u, ExactBitPrefix M (M.app H j) a u ∧ M.app f j = M.ordered j u ∧
        M.app Y j = M.app b.orig.labels (M.ordered j u) ∧
        M.app N j = M.app b.orig.measure (M.ordered j u))
    (_sm : M.Map S M.omega VS) (_om : M.Map O M.omega VO)
    (_xm : M.Map X M.omega VX) (_prMap : M.Map PLabel M.omega VPL)
    (_rankMap : M.Map Lg M.omega M.omega)
    (tower : ∀ j, M.mem j M.omega → SortedLabelStage M κ J (M.app Lg j) (M.app S j) (M.app O j)
      (M.app X j) (M.app Y j) (M.app PLabel j) (M.app N j))
    (fil : ∀ j, M.mem j M.omega → PowerFilter M (M.app Y j) (M.app N j))
    (complete : CountableLabelComplete M κ Q Y N) :
    ¬PackedGameBranch M Ω b.tree l r := by
  obtain ⟨B,bm,wit⟩ := actual_witness_uses_indexed_finite_packed_stages b.keyMap on b.shape wm width
  have nxt j (jw : M.mem j M.omega) : M.mem (M.succ j) M.omega := M.laws.infinity.1.2 _ jw
  have idx j (jw : M.mem j M.omega) : M.mem (M.app B j) M.omega := (bm.2 _ jw).1
  have earlier j (jw : M.mem j M.omega) :
      EarlierWeakCandidate M (M.app b.numeral (M.app B j)) (M.app b.numeral (M.app B (M.succ j))) :=
    (actual_witness_index_active_and_earlier grid inp b.keyMap wm jw (nxt _ jw)
      ((M.mem_succ _ _).mpr (.inr rfl)) (winc _ jw) wit).1
  have adj j (jw : M.mem j M.omega) :
      M.mem (M.ordered (M.app B j) (M.app B (M.succ j))) I ∧
      M.mem (M.ordered (M.app B j) (M.app B (M.succ j))) IE :=
    present _ _ (idx _ jw) (idx _ (nxt _ jw)) (earlier _ jw)
  obtain ⟨EKeys,E,em,ef,eread⟩ := actual_indexed_witness_adjacent_edge_stream bm edge (fun j jw => (adj _ jw).2)
  obtain ⟨PKeys,P,pkm,pm,prRead⟩ := actual_indexed_witness_adjacent_edge_stream bm prj (fun j jw => (adj _ jw).1)
  obtain ⟨K,km,kr⟩ := internal_map_compose bm b.keyMap
  obtain ⟨RO,rom,ror⟩ := internal_map_compose km b.packMap
  have roShape j (jw : M.mem j M.omega) :
      ∃ F T L q, q = M.ordered T L ∧ M.app RO j = M.ordered F q := by
    obtain ⟨F,T,L,u,e,r,_⟩ := b.ordinalPack _ (km.2 _ jw).1
    exact ⟨F,T,L,u,e,(ror _ jw).trans r⟩
  obtain ⟨VF,F,fm,fr⟩ := actual_ordinal_pack_field .space rom roShape
  obtain ⟨VT,T,tm,tr⟩ := actual_ordinal_pack_field .orderType rom roShape
  obtain ⟨VL,L,lm,lr⟩ := actual_ordinal_pack_field .rank rom roShape
  have rows j (jw : M.mem j M.omega) :
      M.app b.op (M.app K j) = M.ordered (M.app F j) (M.ordered (M.app T j) (M.app L j)) ∧
      NativeOrdinalPowerRecord M (M.app b.label (M.app K j)) (M.app b.mass (M.app K j)) θ
        (M.app F j) (M.app T j) (M.app L j) := by
    obtain ⟨F',T',L',u,eu,r,rec⟩ := b.ordinalPack _ (km.2 _ jw).1
    subst u
    have eq := (ror _ jw).trans r
    have f := ord_pack_field_unique (fr _ jw) ⟨F',T',L',_,rfl,eq,rfl⟩
    have t := ord_pack_field_unique (tr _ jw) ⟨F',T',L',_,rfl,eq,rfl⟩
    have l := ord_pack_field_unique (lr _ jw) ⟨F',T',L',_,rfl,eq,rfl⟩
    rw [f,t,l]
    exact ⟨r,rec⟩
  have matchRows j (jw : M.mem j M.omega) :
      M.app Y j = M.app b.label (M.app K j) ∧ M.app N j = M.app b.mass (M.app K j) := by
    obtain ⟨n,z',a',s,wn,zp,ap,key,ns⟩ := wit _ jw
    have keyEq : M.app K j = s := (kr _ jw).trans (map_at b.keyMap ns)
    have ss : M.mem s b.keys := keyEq ▸ (km.2 _ jw).1
    obtain ⟨raw,yy,nn⟩ := b.prepared _ ss
    obtain ⟨j',n',z'',a'',m,v,k',hmv,pv,e⟩ := raw
    obtain ⟨e0,e1,e2,e3⟩ := weak_stage_key_unique k' key
    subst j'; subst n'; subst z''; subst a''
    have wn' : M.app W j = n := map_at wm wn
    have hs : M.sub (M.app H j) n := by
      obtain ⟨u,h,sub⟩ := (width _ jw).2 _ (.inr rfl)
      exact (map_at hm h).symm ▸ wn' ▸ sub
    have pp : ExactBitPrefix M (M.app H j) a v := by
      intro x
      have vv := (map_at hm hmv).symm ▸ pv
      exact (vv x).trans (and_congr_right (fun h => (ap x).trans (and_iff_right (hs _ h))))
    obtain ⟨u,pu,_,yu,nu⟩ := fRead _ jw
    have vu : v = u := M.laws.ext _ _ (fun x => (pp x).trans (pu x).symm)
    subst v
    rw [keyEq,yy,nn,e]
    exact ⟨yu,nu⟩
  have edgeRow j (jw : M.mem j M.omega) :
      M.Map (M.app P j) (M.app Y (M.succ j)) (M.app Y j) ∧
      (∀ g, M.mem g (M.app Y (M.succ j)) → M.sub (M.app (M.app P j) g) g) ∧
      NativeOrdinalFactorRecord M (M.app Y (M.succ j)) (M.app T j) (M.app T (M.succ j))
        (M.app L j) (M.app L (M.succ j)) (M.app P j) (M.app E j) := by
    have pE := prLink _ _ (adj _ jw).1 (adj _ jw).2 _ _ _ _ _ _
      ((congrArg (M.app b.op) (kr _ jw)).symm.trans (rows _ jw).1)
      ((congrArg (M.app b.op) (kr _ (nxt _ jw))).symm.trans (rows _ (nxt _ jw)).1)
    have eEq := (map_at edge (eread _ jw).2).symm.trans
      (congrArg (M.app b.edge) (eread _ jw).1)
    have pEq := (map_at prj (prRead _ jw).2).symm.trans (congrArg (M.app Pi) (prRead _ jw).1)
    rw [pEq,eEq,(matchRows _ jw).1,(matchRows _ (nxt _ jw)).1,
      kr _ jw,kr _ (nxt _ jw)]
    exact ⟨pE.1,pE.2.1,pE.2.2.2⟩
  refine actual_packed_branch_excludes_complete_indexed_candidate (α := θ) grid inp b.keyMap wm bm winc wit ?_
    (fun j jw => (eread _ jw).1 ▸ (eread _ jw).2) b.code ym pm fm lm tower ?_
    (fun j jw => (edgeRow _ jw).1) (fun j g jw => (edgeRow _ jw).2.1 _)
    (fun j jw => (edgeRow _ jw).2.2) fil ?_ complete
  · intro j jw
    have h := (ht.2 _ (idx _ jw)).2
    have e := b.heights _ _ _ _ _ _ (b.keyMap.2 _ (idx _ jw)).2 h
      ((congrArg (M.app b.op) (kr _ jw)).symm.trans (rows _ jw).1)
    exact e ▸ h
  · intro j jw
    have r := (rows _ jw).2
    rw [←(matchRows _ jw).1,←(matchRows _ jw).2] at r
    exact (native_ordinal_power_record_exact
      (fun D h => (matchRows _ jw).1.symm ▸ b.scope _ _ (km.2 _ jw).1 ((matchRows _ jw).2 ▸ h))).mp r
  · intro j D jw h
    exact (matchRows _ jw).1.symm ▸ b.scope _ _ (km.2 _ jw).1 ((matchRows _ jw).2 ▸ h)

end IU13B1.NativeProjection
