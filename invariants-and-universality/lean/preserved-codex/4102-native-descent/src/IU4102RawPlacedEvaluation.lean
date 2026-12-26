import IU4102CausalAddressRun
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem placementProjectionPast (H : ZF V) {takeRaw : Bool} {T a J i S R : V}
    (ha : ord a) (Jproj : PlaceProjection takeRaw T a J) (ia : i ∈ a) (pS : past T i S)
    (rproj : PlaceProjection takeRaw S i R) : past J i R := by
  obtain ⟨J',pJ'⟩ := pastExists H J i
  have equiv (k x : V) : val R k x ↔ val J' k x := by
    rw [rproj.2, valPast pJ', Jproj.2]
    constructor
    · rintro ⟨ki,p,d,f,kp,h,e⟩
      exact ⟨ki,ha.1 i ia k ki,p,d,f,((valPast pS).mp kp).2,h,e⟩
    · rintro ⟨ki,_,p,d,f,kp,h,e⟩
      exact ⟨ki,p,d,f,(valPast pS).mpr ⟨ki,kp⟩,h,e⟩
  have gJ' : fam J' (el i) := by
    constructor
    · intro p hp
      obtain ⟨_,k,ki,z,e⟩ := (pJ' p).mp hp
      exact ⟨k,z,ki,trivial,e⟩
    · intro k ki
      obtain ⟨z,hz⟩ := Jproj.1.2 k (ha.1 i ia k ki)
      exact ⟨z,fun y => (valPast pJ').trans ((and_iff_right ki).trans (hz y))⟩
  have eq := graphValUnique H rproj.1 gJ' equiv
  exact eq.symm ▸ pJ'

theorem causalPayloadTypes {w a L W C E A G K M P Base Sym Paths i R d f : V}
    (logical : LogicalAddressPlan w a C Base Sym Paths)
    (st : CausalPlacementValue w a L W C E A G K M P Base Sym Paths i R d f)
    (noTop : i ≠ a) :
    (void i → graph d (el w) (fun x => graph x (el w) Bits)) ∧
    (∀ j, succ j i → graph d (el w) (fun S => sub S w)) ∧
    (lim i → graph d (el w) (fun p => maps p w w)) := by
  rcases st with ⟨e,_⟩|⟨_,⟨zi,id',_⟩|⟨j,_,_,_,_,_,_,sj,_,_,_,_,_,_,⟨m,g,phys⟩,_⟩|⟨li,id',_⟩⟩
  · exact (noTop e).elim
  · exact ⟨fun _ => logical.baseTypes i d id',
      fun j s => (zi j (succMem s)).elim,fun l => (l.1 zi).elim⟩
  · refine ⟨fun z => (z j (succMem sj)).elim,fun _ _ => ?_,fun l => (l.2 ⟨j,sj⟩).elim⟩
    rcases phys with ⟨_,_,_,_,_,h⟩|⟨_,e⟩
    · exact h.1
    · exact e ▸ g.1
  · exact ⟨fun z => (li.1 z).elim,fun j s => (li.2 ⟨j,s⟩).elim,fun _ => logical.pathTypes i d id'⟩

theorem causalPlacementAddressStep {w a L W C E A G K M P Base Sym Paths i R d f D : V}
    (st : CausalPlacementValue w a L W C E A G K M P Base Sym Paths i R d f)
    (id' : val D i d) : AddressStep w C a L W A G K M P D i R f := by
  rcases st with ⟨e,ad,k⟩|⟨ia,⟨zi,_,h⟩|⟨j,p,_,prev,g,k,d',sj,ip,_,jv,jg,jk,jd,_,ar⟩|⟨li,_,ar⟩⟩
  · exact .inl ⟨e,d,ad,k⟩
  · exact .inr ⟨ia,.inl ⟨zi,h ▸ id'⟩⟩
  · exact .inr ⟨ia,.inr (.inl ⟨j,sj,p,d,prev,g,k,d',ip,id',jv,jg,jk,jd,ar⟩)⟩
  · exact .inr ⟨ia,.inr (.inr ⟨li,d,id',ar⟩)⟩

/-- The paired stage history is exactly one raw diagram together with
its original, independently defined address evaluator. The prefix
input in every stage is the restriction of this same final evaluation. -/
theorem actualRawPlacedEvaluation (H : ZF V)
    {w a L W C E Q P Base Sym Paths : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (space : SpacedLadders w a L) (word : PhysicalWordBijections w a L W)
    (layout : RawAddressLayout w a L W P) (logical : LogicalAddressPlan w a C Base Sym Paths) :
    ∃ A G K M T D J,
      RecGraph placementProgram (placementEnvironment w a L W C E A G K M P Base Sym Paths) a T ∧
      PlaceProjection true T a D ∧ PlaceProjection false T a J ∧
      RawAddressData w a D ∧ RawEvaluation w C a L W A G K M P D J := by
  obtain ⟨A,hA,tA⟩ := occupiedBank H hw ha lad tw
  obtain ⟨G,K,hG,hK,tag⟩ := actualBinaryTagBanks H hw ha tw lad
  obtain ⟨M,hM,eM⟩ := uniformCodeLiftBank (C := C) H hw ha lad hA
  obtain ⟨T,t⟩ := actualPairedAddressRun H hw ha lad tw space word layout logical hA tA hG hK tag hM eM
  have run (i p : V) (ia : i ∈ a) (ip : val T i p) : ∃ S R d f,
      past T i S ∧ PlaceProjection false S i R ∧ pair p d f ∧ RankedRoster w C i f ∧
      CausalPlacementValue w a L W C E A G K M P Base Sym Paths i R d f := by
    obtain ⟨S,ps,st⟩ := t.2 i p ia ip
    obtain ⟨R,d,f,pr,pp,rf,c⟩ :=
      (placementProgramRead w a L W C E A G K M P Base Sym Paths i S p).mp st
    exact ⟨S,R,d,f,ps,pr,pp,rf,c⟩
  have pairs (i p : V) (ip : val T i p) : ∃ d f, pair p d f := by
    obtain ⟨_,_,d,f,_,_,pp,_⟩ := run i p (typed t.1 ip).1 ip
    exact ⟨d,f,pp⟩
  obtain ⟨D,pD⟩ := placeProjectionExists H true t.1 pairs
  obtain ⟨J,pJ⟩ := placeProjectionExists H false t.1 pairs
  have rawTypes (i d : V) (vd : val D i d) :
      (void i → graph d (el w) (fun x => graph x (el w) Bits)) ∧
      (∀ j, succ j i → graph d (el w) (fun S => sub S w)) ∧
      (lim i → graph d (el w) (fun p => maps p w w)) := by
    obtain ⟨ia,p,d',_,ip,pp,e⟩ := (pD.2 i d).mp vd
    obtain ⟨_,_,d'',_,_,_,pp',_,cv⟩ := run i p ia ip
    have eq : d = d'' := e.trans (pairInj pp pp').1
    exact eq.symm ▸ causalPayloadTypes logical cv (fun h => noSelfMem H a (h ▸ ia))
  refine ⟨A,G,K,M,T,D,J,t,pD,pJ,
    ⟨pD.1, fun i d vd => (rawTypes i d vd).1,fun i j d vd => (rawTypes i d vd).2.1 j,
      fun i d vd => (rawTypes i d vd).2.2⟩,pJ.1,?_⟩
  intro i f ia vf
  obtain ⟨_,p,_,f',ip,pp,e⟩ := (pJ.2 i f).mp vf
  obtain ⟨S,R,d,f'',ps,rp,pp',rank,cv⟩ := run i p ia ip
  have eq : f = f'' := e.trans (pairInj pp pp').2
  have vd : val D i d := (pD.2 i d).mpr ⟨ia,p,d,f'',ip,pp',rfl⟩
  exact ⟨R,placementProjectionPast H ha pJ ia ps rp,eq.symm ▸ rank,
    eq.symm ▸ causalPlacementAddressStep cv vd⟩

end IU4102.Native
