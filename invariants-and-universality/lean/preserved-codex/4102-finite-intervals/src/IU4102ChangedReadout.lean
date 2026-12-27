import IU4102LiveInclusion
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def CoveredBy (E B j b D : V) : Prop :=
  ∀ J t k x, val B D J → val J j t → val b k x → hit E j x t

theorem FixedBank.changedReadout (H : ZF V)
    {w a L W C E Q P A G K M X B i j D b U : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (sj : succ j i) (ux : U ∈ X) (gb : RankedRoster w C i b)
    (cov : CoveredBy E B j b D) (ch : SuccessorChange w a L W E B i j D b U) :
    ∃ J J' R f t m p, val B D J ∧ val B U J' ∧ val J' i f ∧ past J i R ∧
      (∀ k, k ∈ i → ∀ r, val J' k r ↔ val J k r) ∧
      LiveSuccessor w C E A G K M P U i j R f t b m p ∧ PhysicalMaskAt w a L W i m p := by
  obtain ⟨J,t,p,dj,jt,⟨m,ms,ph⟩,c⟩ := ch
  obtain ⟨J',uj⟩ := total h.family ux
  obtain ⟨f,jf⟩ := total ((h.eval U J').mp uj).2.1 ia
  obtain ⟨before,R,pr,st⟩ := firstFreeEvaluation H hw ha lad tw h ia dj c uj jf
  have branch := (st.resolve_left fun e => noSelfMem H a (e.1 ▸ ia)).2
  obtain ⟨j',s',step⟩ := (branch.resolve_left fun e => e.1 j (succMem sj)).resolve_right
    fun e => e.1.2 ⟨j,sj⟩
  have e := predEq H s' sj
  subst j'
  refine ⟨J,J',R,f,t,m,p,dj,uj,jf,pr,before,
    ⟨step,(valPast pr).mpr ⟨succMem sj,jt⟩,(c.2 i p).mpr ⟨ia,.inl ⟨rfl,rfl⟩⟩,gb,ms,?_⟩,ph⟩
  intro k x kx l y ly
  obtain ⟨n,z,nz,yz⟩ := cov J t k x dj jt kx l y ly
  exact ⟨n,z,nz,(towerEquiv H tw lad ha (.inl (ha.1 i ia j (succMem sj)))).2.1 y z yz⟩

theorem FixedBank.changeTest (H : ZF V)
    {w a L W C E Q P A G K M X B i j D b U D' b' U' : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (sj : succ j i) (ux : U ∈ X) (ux' : U' ∈ X)
    (gb : RankedRoster w C i b) (gb' : RankedRoster w C i b')
    (cov : CoveredBy E B j b D) (cov' : CoveredBy E B j b' D')
    (ch : SuccessorChange w a L W E B i j D b U) (ch' : SuccessorChange w a L W E B i j D' b' U') :
    (∀ k, k ∈ i → (IncludedAt B E k U U' ↔ IncludedAt B E k D D')) ∧
    (IncludedAt B E i U U' → hit E i b b') ∧
    (InclBefore B E i D D' → hit E i b b' → IncludedAt B E i U U') := by
  obtain ⟨J,T,R,f,t,m,p,dj,ut,tf,pr,early,v,ph⟩ :=
    h.changedReadout H hw ha lad tw ia sj ux gb cov ch
  obtain ⟨J',T',S,g,t',m',p',dj',ut',tg,ps,early',v',ph'⟩ :=
    h.changedReadout H hw ha lad tw ia sj ux' gb' cov' ch'
  have rd := (h.raw U).mp ux
  have rd' := (h.raw U').mp ux'
  have rp := evaluationPast ha ia ((h.eval D J).mp dj).2 pr
  have sp := evaluationPast ha ia ((h.eval D' J').mp dj').2 ps
  have inc := liveSuccessorHit H hw ha lad tw h.toFixedHardware ia sj rp sp rd rd' v v' ph ph'
  have e := h.includedRead ut ut' tf tg
  refine ⟨?_,fun a => inc.1 (e.mp a),?_⟩
  · intro k ki
    obtain ⟨r,kr⟩ := total rp.family ki
    obtain ⟨s,ks⟩ := total sp.family ki
    have jr := ((valPast pr).mp kr).2
    have js := ((valPast ps).mp ks).2
    exact (h.includedRead ut ut' ((early k ki r).mpr jr) ((early' k ki s).mpr js)).trans
      (h.includedRead dj dj' jr js).symm
  · intro prev hit'
    exact e.mpr (inc.2 (fun k r s kr ks =>
      (h.includedRead dj dj' ((valPast pr).mp kr).2 ((valPast ps).mp ks).2).mp
        (prev k (typed rp.family kr).1)) hit')

end IU4102.Native
