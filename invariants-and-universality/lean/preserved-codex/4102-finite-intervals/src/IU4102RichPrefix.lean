import IU4102FirstDifferences
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


theorem incomparableReals (H : ZF V) {w : V} (hw : omega w) :
    ∃ x y, RealRoster w x ∧ RealRoster w y ∧ ¬ RosterSubset x y ∧ ¬ RosterSubset y x := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨o,ow,so⟩ := hw.1.2 z zw
  obtain ⟨N,g,n⟩ := binaryIndicators H w z o zz so
  obtain ⟨p,np⟩ := total g zw
  obtain ⟨q,nq⟩ := total g ow
  obtain ⟨x,gx,ex'⟩ := constantGraph (A := el w) (B := fun c => graph c (el w) Bits)
    H ⟨w,fun _ => Iff.rfl⟩ (typed g np).2
  obtain ⟨y,gy,ey⟩ := constantGraph (A := el w) (B := fun c => graph c (el w) Bits)
    H ⟨w,fun _ => Iff.rfl⟩ (typed g nq).2
  have zo := succMem so
  have ne : p ≠ q := fun e => (show z ≠ o from fun b => noSelfMem H o (b ▸ zo)) (n z o p np (e.symm ▸ nq))
  refine ⟨x,y,gx,gy,?_,?_⟩
  · intro h
    obtain ⟨k,hk⟩ := h z p ((ex' z p).mpr ⟨zw,rfl⟩)
    exact ne ((ey k p).mp hk).2
  · intro h
    obtain ⟨k,hk⟩ := h z q ((ey z q).mpr ⟨zw,rfl⟩)
    exact ne ((ex' k q).mp hk).2.symm

theorem FixedDiagram.alternatePoint (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O i D₀ J₀ : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (ev : val B D₀ J₀)
    (x : V) (rx : RealRoster w x) :
    ∃ D S, D ∈ X ∧ FirstEntry w a L W i x S ∧ ChangeAt a D₀ i S D ∧ meet R i D₀ D := by
  have dx := (typed h.family ev).1
  have rd := (h.raw D₀).mp dx
  obtain ⟨S,fit,es⟩ := firstEntryExists H hw lad h.spaced h.words ia rx
  obtain ⟨D,ed⟩ := changeAtExists H rd.family i S
  have ch := (ed D).mpr rfl
  have din := (h.raw D).mpr (changeAtTyped rd fit ch)
  obtain ⟨J,dj⟩ := total h.family din
  obtain ⟨f,jf⟩ := total ((h.eval D J).mp dj).2.1 ia
  obtain ⟨early,_,_,_⟩ := firstFreeEvaluation H hw ha lad tw h.toFixedBank ia ev ch dj jf
  refine ⟨D,S,din,(es S).mpr rfl,ch,?_⟩
  intro j ji
  obtain ⟨g,jg⟩ := total ((h.eval D₀ J₀).mp ev).2.1 (ha.1 i ia j ji)
  have self := (h.equivalence (ha.1 i ia) (show sub X X from fun _ h => h)).1 D₀ dx j ji
  exact (h.cutRead (ha.1 i ia j ji) ev dj jg ((early j ji g).mpr jg)).mpr
    ((h.cutRead (ha.1 i ia j ji) ev ev jg jg).mp self)

theorem FixedDiagram.richPoint (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) :
    ∃ d, RichPoint a X R d := by
  obtain ⟨x,y,gx,gy,nxy,_⟩ := incomparableReals H hw
  obtain ⟨d,j,dx,ev,good⟩ := h.toFixedBank.goodPoint H hw ha lad tw
  refine ⟨d,dx,?_⟩
  intro i ia
  obtain ⟨D,S,din,sx,ds,md⟩ := h.alternatePoint H hw ha lad tw ia ev x gx
  obtain ⟨U,T,uin,ty,ut,mu⟩ := h.alternatePoint H hw ha lad tw ia ev y gy
  by_cases p : rel R i d D
  · refine ⟨U,dx,uin,mu,?_⟩
    intro q'
    have du := (h.evaluateRank ia din uin).mpr (labelTrans h.labels
      (labelSymm ((h.evaluateRank ia dx din).mp p)) ((h.evaluateRank ia dx uin).mp q'))
    obtain ⟨_,J,J',f,g,dj,uj,jf,jg,eq,_⟩ :=
      h.firstFreePair H hw ha lad tw ia ev good gx gy din uin sx ty ds ut
    exact nxy (eq.mp ((h.cutRead ia dj uj jf jg).mp du).1)
  · exact ⟨D,dx,din,md,p⟩

end IU4102.Native
