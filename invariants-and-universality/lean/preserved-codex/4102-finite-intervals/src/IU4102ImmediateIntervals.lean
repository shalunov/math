import IU4102ProbeRoster
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem probeRosterTyped {w L P B N i I S z u v t D f : V}
    (zz : void z) (r : ProbeRoster w L P B N i I S z u v t D f) : RealRoster w f := by
  refine retype r.1 ?_
  intro k x kx
  have rx := ((r.2 k x).mp kx).2
  refine retype rx.1 ?_
  intro j b jb
  rcases ((rx.2 j b).mp jb).2 with ⟨_,sb⟩|⟨_,e⟩
  · exact .inr ⟨z,zz,sb⟩
  · exact .inl (e.symm ▸ zz)

theorem probeRosterHit (H : ZF V)
    {w a L P B N i I S z u v t C E D₀ X R D D' J J' f g x y : V}
    (plan : CoordinatePlan w a I S z u v t) (ia : i ∈ a)
    (read : ReadsClass C E w L P B N i D₀ X R)
    (dx : D ∈ X) (dx' : D' ∈ X) (rd : meet R i D₀ D) (rd' : meet R i D₀ D')
    (dj : val B D J) (dj' : val B D' J') (jf : val J i f) (jg : val J' i g)
    (rf : RankedRoster w C i f) (rg : RankedRoster w C i g)
    (rx : ProbeRoster w L P B N i I S z u v t D x)
    (ry : ProbeRoster w L P B N i I S z u v t D' y) :
    hit E i f g ↔ RosterSubset x y := by
  have ker {k l s b m n : V} (ks : val f k s) (lb : val g l b) (km : val x k m) (ln : val y l n) :
      rel E i s b ↔ m = n :=
    (read D D' J J' f g k l s b dx dx' rd rd' dj dj' jf jg ks lb
      (typed rf ks).2 (typed rg lb).2).trans
        (probeRealExact H plan ia ((rx.2 k m).mp km).2 ((ry.2 l n).mp ln).2).symm
  constructor
  · intro h k m km
    obtain ⟨s,ks⟩ := total rf (typed rx.1 km).1
    obtain ⟨l,b,lb,sb⟩ := h k s ks
    obtain ⟨n,ln⟩ := total ry.1 (typed rg lb).1
    exact ⟨l,((ker ks lb km ln).mp sb).symm ▸ ln⟩
  · intro h k s ks
    obtain ⟨m,km⟩ := total rx.1 (typed rf ks).1
    obtain ⟨l,lm⟩ := h k m km
    obtain ⟨b,lb⟩ := total rg (typed ry.1 lm).1
    exact ⟨l,b,lb,(ker ks lb km lm).mpr rfl⟩

theorem FixedDiagram.oneStepCoding (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O i j d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (sj : succ i j) (ja : le j a) (td : tail i j d) :
    RelativeCoding X R C E i j d := by
  obtain ⟨I,S,z,u,v,t,plan⟩ := actualCoordinatePlan H hw ad cnt
  have ia := subOfLe ha ja i (succMem sj)
  have one := oneStepLength H plan.root.2 sj td
  have da := leTrans ha (lengthLe H (leOrd ha ja) td) ja
  have za : le z a := .inl (subOfLe ha da z (succMem one))
  rintro Z ⟨D₀,d₀,ed⟩
  obtain ⟨J₀,j₀⟩ := total h.family d₀
  obtain ⟨N,read⟩ := classProbes H h hw ha lad tw ia j₀
  have typeAt {D f : V} (r : ProbeRoster w L P B N i I S z u v t D f) : RankedRoster w C z f := by
    have rr := probeRosterTyped plan.root.2 r
    exact retype rr (fun _ _ e => (zeroCode tw za plan.root.2).mpr (typed rr e).2)
  obtain ⟨m,gm,em⟩ := makeGraph (A := el Z) (B := row C d) H ⟨Z,fun _ => Iff.rfl⟩
    (ProbeRoster w L P B N i I S z u v t)
    (ex (both (pairF 1 2 0) (probeRosterF 3 4 5 6 7 8 9 10 11 12 13 14 2 0)))
    (push w (push L (push P (push B (push N (push i (push I (push S (push z
      (push u (push v fun _ => t)))))))))))
    (by intros; simp only [exS,andS,pairS,probeRosterS,push])
    (fun _ f _ r => (successorDiagramRow H tw da one f).mpr (typeAt r))
    (fun D _ => probeRosterExists H w L P B N i I S z u v t D)
  refine ⟨m,gm,?_⟩
  intro D D' x y mx my
  obtain ⟨dz,rx⟩ := (em D x).mp mx
  obtain ⟨dz',ry⟩ := (em D' y).mp my
  obtain ⟨dx,rd⟩ := (ed D).mp dz
  obtain ⟨dx',rd'⟩ := (ed D').mp dz'
  obtain ⟨J,dj⟩ := total h.family dx
  obtain ⟨J',dj'⟩ := total h.family dx'
  have ev := ((h.eval D J).mp dj).2
  have ev' := ((h.eval D' J').mp dj').2
  obtain ⟨f,jf⟩ := total ev.1 ia
  obtain ⟨g,jg⟩ := total ev'.1 ia
  have rf := (ev.2 i f ia jf).choose_spec.2.1
  have rg := (ev'.2 i g ia jg).choose_spec.2.1
  have e := h.equivalence (ha.1 i ia) (show sub X X from fun _ h => h)
  have early := e.2.2 D D₀ D' dx d₀ dx' (e.2.1 D₀ D d₀ dx rd) rd'
  have last : meet R j D D' ↔ rel R i D D' :=
    ⟨fun m => m i (succMem sj),fun v k kj => ((sj k).mp kj).elim (early k) (fun e => e.symm ▸ v)⟩
  have left := probeRosterHit H plan ia read dx dx' rd rd' dj dj' jf jg rf rg rx ry
  have right := probeRosterHit H plan ia read dx' dx rd' rd dj' dj jg jf rg rf ry rx
  exact last.trans ((h.cutRead ia dj dj' jf jg).trans
    ((and_congr (left.trans (realRosterHit H tw za plan.root.2 (typeAt rx)).symm)
      (right.trans (realRosterHit H tw za plan.root.2 (typeAt ry)).symm)).trans
        (successorRosterKernel H tw da one (typeAt rx) (typeAt ry)).symm))

/-- On the original space at every height, both sides of each immediate
interval bound. Attainment needs only the single good point. -/
theorem FixedDiagram.immediateIntervals (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q) :
    ∀ i j d, succ i j → le j a → tail i j d →
      (∀ D, cls (el X) (meet R i) D → emb (cls (el D) (meet R j)) (row Q d)) ∧
      ∃ D, cls (el X) (meet R i) D ∧ emb (row Q d) (cls (el D) (meet R j)) := by
  intro i j d sj ja td
  exact ⟨h.upperFromCoding H ha lad tw (succMem sj) ja td
    (fun _ => h.oneStepCoding H hw ad ha cnt lad tw sj ja td),
    h.oneStepAttainment H hw ha lad tw sj ja td⟩

end IU4102.Native
