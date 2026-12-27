import IU4102ParentNames
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem parentNamePast {w j i p J R N k m : V} (sj : succ j i) (pl : ParentPlan w j p)
    (pr : past J i R) : ParentName N p J k m ↔ ParentName N p R k m := by
  constructor
  · rintro ⟨r,x,q,⟨n,t,pn,rt,nx⟩,qx,qm⟩
    exact ⟨r,x,q,⟨n,t,pn,(valPast pr).mpr ⟨(sj r).mpr (pl.typed k r n pn).2.1,rt⟩,nx⟩,qx,qm⟩
  · rintro ⟨r,x,q,⟨n,t,pn,rt,nx⟩,qx,qm⟩
    exact ⟨r,x,q,⟨n,t,pn,((valPast pr).mp rt).2,nx⟩,qx,qm⟩

theorem edgeProbeRead (H : ZF V) {w a L W P D J i j k R p M U f N n m : V}
    (lay : RawAddressLayout w a L W P) (rd : RawAddressData w a D) (gj : fam J (el a))
    (sj : succ j i) (pr : past J i R) (ip : val P i p)
    (im : val D i M) (ku : val M k U) (jf : val R j f) :
    EdgeProbe N P D J i k n m ↔
      (void n ∧ SelectedName N j U f m) ∨ (¬ void n ∧ ParentName N p R k m) := by
  have pl := lay.plan i j p ip sj
  refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_)
  · refine ⟨?_,fun v => ⟨j,U,M,f,sj,im,ku,((valPast pr).mp jf).2,v⟩⟩
    rintro ⟨j',U',M',f',sj',im',ku',jf',h⟩
    have e := succUniq H sj' sj
    have e' := unique rd.family im' im
    subst j'; subst M'
    have eu := unique (rd.successor i j M im sj) ku' ku
    have ef := unique gj jf' ((valPast pr).mp jf).2
    subst U'; subst f'
    exact h
  · refine ⟨?_,fun h => ⟨p,ip,(parentNamePast sj pl pr).mpr h⟩⟩
    rintro ⟨p',ip',h⟩
    exact (parentNamePast sj pl pr).mp ((unique lay.parents ip' ip) ▸ h)

theorem edgeProbeKernel (H : ZF V)
    {w a L W C E Q A G K M P i j D D' J J' R S f g k l x y N J₀ : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (b : FixedHardware w a L C E W P A G K M)
    (ia : i ∈ a) (sj : succ j i) (gN : graph N (OccurrenceDomain C E J₀ i) (el w)) (names : ExactNames N E)
    (rd : RawAddressData w a D) (rd' : RawAddressData w a D')
    (ev : RawEvaluation w C a L W A G K M P D J) (ev' : RawEvaluation w C a L W A G K M P D' J')
    (pr : past J i R) (ps : past J' i S) (cr : CoversRows N i J) (cs : CoversRows N i J')
    (left : RawSuccessorAt w C A G K M P D i j R f)
    (right : RawSuccessorAt w C A G K M P D' i j S g)
    (kx : val f k x) (ly : val g l y) :
    rel E i x y ↔ ∀ n m, n ∈ w → m ∈ w → (EdgeProbe N P D J i k n m ↔ EdgeProbe N P D' J' i l n m) := by
  obtain ⟨p,d,t,gg,h,c,ip,id',jt,jg,jh,jc,hf⟩ := left
  obtain ⟨q,d',t',gg',h',c',iq,id'',jt',jg',jh',jc',hg⟩ := right
  have ep := unique b.layout.parents iq ip
  have eg := unique b.first jg' jg
  have eh := unique b.second jh' jh
  have ec := unique b.defaults jc' jc
  subst q; subst gg'; subst h'; subst c'
  have one (r s n m : V) (u : ParentCoord p k r n) (v : ParentCoord p l s m) : r = s :=
    physicalParentRank H lad b.spaced ((b.parents i p k r n ip).mp u)
      ((b.parents i p l s m ip).mp v)
  have rr := evaluationPast ha ia ev pr
  have rs := evaluationPast ha ia ev' ps
  have gd := rd.successor i j d id' sj
  have gd' := rd'.successor i j d' id'' sj
  obtain ⟨U,ku⟩ := total gd (typed hf.1 kx).1
  obtain ⟨V',lv⟩ := total gd' (typed hg.1 ly).1
  have pl := b.layout.plan i j p ip sj
  have rv : CoversRows N i R := fun r t k x ri rt kx => cr r t k x ri ((valPast pr).mp rt).2 kx
  have sv : CoversRows N i S := fun r t k x ri rt kx => cs r t k x ri ((valPast ps).mp rt).2 kx
  obtain ⟨Y,Z,uY,vZ,ker⟩ := successorNamesAndParent H hw ha lad tw (.inl ia) sj
    b.defaults b.codes b.reads pl rr.family rs.family rr.typedRows rs.typedRows one
    (b.tags j gg h jg jh) gd gd' (rr.typedRows j t jt) (rs.typedRows j t' jt')
    ku lv ((hf.2 k x).mp kx).2 ((hg.2 l y).mp ly).2 gN
    (fun m z _ mz => rv j t m z (succMem sj) jt mz)
    (fun m z _ mz => sv j t' m z (succMem sj) jt' mz) (names j)
  have par := parentNameKernel H sj pl one rr rs gN names rv sv
  have left (n m : V) := edgeProbeRead (N := N) (n := n) (m := m) H b.layout rd ev.1 sj pr ip id' ku jt
  have right (n m : V) := edgeProbeRead (N := N) (n := n) (m := m) H b.layout rd' ev'.1 sj ps ip id'' lv jt'
  refine ker.trans ⟨?_,?_⟩
  · rintro ⟨rfl,hp⟩ n m _ mw
    exact (left n m).trans ((or_congr (and_congr_right fun _ => (uY m).symm.trans (vZ m))
      (and_congr_right fun _ => par.mp hp m mw)).trans (right n m).symm)
  · intro eq
    obtain ⟨z,zw,zz⟩ := hw.1.1
    obtain ⟨o,ow,so⟩ := hw.1.2 z zw
    have no : ¬ void o := fun h => h z (succMem so)
    have query (n m : V) (nw : n ∈ w) (mw : m ∈ w) :=
      (left n m).symm.trans ((eq n m nw mw).trans (right n m))
    refine ⟨ext H fun m => ?_,par.mpr ?_⟩
    · by_cases mw : m ∈ w
      · exact (uY m).trans ((by simpa [zz] using query z m zw mw :
          SelectedName N j U t m ↔ SelectedName N j V' t' m).trans (vZ m).symm)
      · have none {j U t : V} (v : SelectedName N j U t m) : False := by
          obtain ⟨_,_,_,_,_,_,h⟩ := v
          exact mw (typed gN h).2
        exact ⟨fun my => (none ((uY m).mp my)).elim,fun mz => (none ((vZ m).mp mz)).elim⟩
    · intro m mw
      simpa [no] using query o m ow mw

end IU4102.Native
