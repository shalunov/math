import IU4102FirstFreeHit
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem FixedDiagram.cutRead {w a L C E Q W P A G K M X B F' R Y q O i D U J T f g : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ia : i ∈ a) (dj : val B D J) (ut : val B U T) (jf : val J i f) (tg : val T i g) :
    rel R i D U ↔ hit E i f g ∧ hit E i g f := by
  refine (h.atRank i D U ia).trans ⟨?_,fun hits =>
    ⟨(typed h.family dj).1,(typed h.family ut).1,J,T,f,g,dj,ut,jf,tg,hits⟩⟩
  rintro ⟨_,_,J',T',f',g',dj',ut',jf',tg',hits⟩
  have e := unique h.family dj' dj
  have e' := unique h.family ut' ut
  subst J'; subst T'
  have ef := unique ((h.eval D J).mp dj).2.1 jf' jf
  have eg := unique ((h.eval U T).mp ut).2.1 tg' tg
  subst f'; subst g'
  exact hits

/-- Both oriented inclusion tests hold on the actual evaluated graph.
This statement also records the exact same fixed raw prefix. -/
theorem FixedDiagram.firstFreePair (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O i D₀ J₀ x y S T D U : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (anchor : val B D₀ J₀) (good : ∀ j t, val J₀ j t → DistinctNodes E j t)
    (gx : RealRoster w x) (gy : RealRoster w y)
    (dx : D ∈ X) (ux : U ∈ X)
    (sx : FirstEntry w a L W i x S) (ty : FirstEntry w a L W i y T)
    (ds : ChangeAt a D₀ i S D) (ut : ChangeAt a D₀ i T U) :
    meet R i D U ∧
    ∃ J J' f g, val B D J ∧ val B U J' ∧ val J i f ∧ val J' i g ∧
      (hit E i f g ↔ RosterSubset x y) ∧ (hit E i g f ↔ RosterSubset y x) := by
  obtain ⟨J,dj⟩ := total h.family dx
  obtain ⟨J',uj⟩ := total h.family ux
  have ev := ((h.eval D J).mp dj).2
  have ev' := ((h.eval U J').mp uj).2
  obtain ⟨f,jf⟩ := total ev.1 ia
  obtain ⟨g,jg⟩ := total ev'.1 ia
  obtain ⟨before,V₀,pv,st⟩ := firstFreeEvaluation H hw ha lad tw h.toFixedBank ia anchor ds dj jf
  obtain ⟨before',V₁,pv',st'⟩ := firstFreeEvaluation H hw ha lad tw h.toFixedBank ia anchor ut uj jg
  have e := pastUnique H pv' pv
  subst V₁
  have r := evaluationPast ha ia ((h.eval D₀ J₀).mp anchor).2 pv
  have distinct (j t : V) (jt : val V₀ j t) := good j t ((valPast pv).mp jt).2
  have rd := (h.raw D).mp dx
  have ru := (h.raw U).mp ux
  have ids := (ds.2 i S).mpr ⟨ia,.inl ⟨rfl,rfl⟩⟩
  have iut := (ut.2 i T).mpr ⟨ia,.inl ⟨rfl,rfl⟩⟩
  refine ⟨?_,J,J',f,g,dj,uj,jf,jg,
    fixedFirstHit H hw ha lad tw h.toFixedHardware ia r distinct gx gy rd ru ids iut sx ty st st',
    fixedFirstHit H hw ha lad tw h.toFixedHardware ia r distinct gy gx ru rd iut ids ty sx st' st⟩
  intro j ji
  have ja := ha.1 i ia j ji
  obtain ⟨t,jt⟩ := total r.family ji
  have j₀ := ((valPast pv).mp jt).2
  have hit' : hit E j t t := fun k v kv =>
    ⟨k,v,kv,(towerEquiv H tw lad ha (.inl ja)).1 v (typed (r.typedRows j t jt) kv).2⟩
  exact (h.cutRead ja dj uj ((before j ji t).mpr j₀) ((before' j ji t).mpr j₀)).mpr ⟨hit',hit'⟩

theorem oneStepLength (H : ZF V) {u v d z : V} (zz : void z) (s : succ u v)
    (td : tail u v d) : succ z d := by
  have zd := emptyBelow H zz td.1 (strictTailPositive H (succMem s) td)
  obtain ⟨od,f,g,_,order⟩ := td
  have atU (x : V) (xd : x ∈ d) : val f x u := by
    obtain ⟨r,xr⟩ := total g xd
    have h := (typed g xr).2
    exact ((s r).mp h.1).resolve_left h.2 ▸ xr
  intro x
  constructor
  · intro xd
    have zx : void x := fun y yx =>
      noSelfMem H u ((order y x u u (atU y (od.1 x xd y yx)) (atU x xd)).mp yx)
    exact .inr (emptyEq H zx zz)
  · rintro (xz|rfl)
    · exact (zz x xz).elim
    · exact zd

/-- The actual interval from any cut to its immediate successor admits
an internally coded placement of the entire first quotient row. -/
theorem FixedDiagram.oneStepPlacement (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O u v d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (s : succ u v) (va : le v a) (td : tail u v d) :
    RelativePlacing X R C E u v d := by
  obtain ⟨z,_,zz⟩ := hw.1.1
  have one := oneStepLength H zz s td
  have ua := subOfLe ha va u (succMem s)
  have da := leTrans ha (lengthLe H (leOrd ha va) td) va
  have za : le z a := .inl (subOfLe ha da z (succMem one))
  have typedS (x : V) (cx : row C d x) : RealRoster w x := by
    have g := (successorDiagramRow H tw da one x).mp cx
    exact retype g fun _ _ v => (zeroCode tw za zz).mp (typed g v).2
  obtain ⟨D₀,J₀,d₀,ev,good⟩ := h.toFixedBank.goodPoint H hw ha lad tw
  obtain ⟨m,gm,em⟩ := firstFreeMap H hw lad h.spaced h.words ua h.raw d₀ (rowSet tw.1 da) typedS
  refine ⟨m,gm,?_⟩
  intro x y D U xd yu
  obtain ⟨cx,S,sx,ds⟩ := (em x D).mp xd
  obtain ⟨cy,T,ty,ut⟩ := (em y U).mp yu
  obtain ⟨early,J,J',f,g,dj,uj,jf,jg,l,r⟩ := h.firstFreePair H hw ha lad tw ua ev good
    (typedS x cx) (typedS y cy) (typed gm xd).2 (typed gm yu).2 sx ty ds ut
  have gx := (successorDiagramRow H tw da one x).mp cx
  have gy := (successorDiagramRow H tw da one y).mp cy
  have last : rel E d x y ↔ rel R u D U :=
    (successorRosterKernel H tw da one gx gy).trans
      ((and_congr ((realRosterHit H tw za zz gx).trans l.symm)
        ((realRosterHit H tw za zz gy).trans r.symm)).trans (h.cutRead ua dj uj jf jg).symm)
  refine ⟨early,last.trans ⟨?_,fun m => m u (succMem s)⟩⟩
  intro end' i iv
  exact ((s i).mp iv).elim (early i) (fun e => e.symm ▸ end')

theorem FixedDiagram.oneStepAttainment (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O u v d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (s : succ u v) (va : le v a) (td : tail u v d) :
    ∃ D, cls (el X) (meet R u) D ∧ emb (row Q d) (cls (el D) (meet R v)) :=
  h.attainFromPlacement H ha lad tw (succMem s) va td (h.oneStepPlacement H hw ha lad tw s va td)

end IU4102.Native
