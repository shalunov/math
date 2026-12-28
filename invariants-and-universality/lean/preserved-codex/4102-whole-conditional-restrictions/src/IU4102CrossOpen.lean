import IU4102CrossCodes
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p e u v U₀ U₁ V₀ V₁ V₂ V₃ P x y d T : V}
variable {k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' : V}
variable {priv₀ priv₁ local₀ local₁ priv₀' priv₁' local₀' local₁' : Prop}

/-- Each component moves by its own fixed action at the two chart parameters. -/
def CrossMoves (w a L W V₀ V₁ V₂ V₃ U₀ U₁ x y : V) : Prop :=
  (∀ A C, val V₀ x A → val V₂ y C → DiagramMove w a L W U₀ A C) ∧
  (∀ B D, val V₁ x B → val V₃ y D → DiagramMove w a L W U₁ B D)

theorem CrossCodes.read (prod : StreamProduct w u v)
    (one : RawChart w X V₀ V₁) (two : RawChart w X V₂ V₃)
    (codes : CrossCodes w a L W u v V₀ V₁ V₂ V₃ U₀ U₁ P) {s : V}
    (sx : val u s x) (sy : val v s y) :
    s ∈ P ↔ CrossMoves w a L W V₀ V₁ V₂ V₃ U₀ U₁ x y := by
  constructor
  · intro sp
    obtain ⟨_,x',y',A,B,C,D,sx',sy',xa,xb,yc,yd,ac,bd⟩ := (codes s).mp sp
    cases unique prod.fst sx sx'
    cases unique prod.snd sy sy'
    exact ⟨fun _ _ xa' yc' => unique one.1 xa xa' ▸ unique two.1 yc yc' ▸ ac,
      fun _ _ xb' yd' => unique one.2 xb xb' ▸ unique two.2 yd yd' ▸ bd⟩
  intro mv
  obtain ⟨A,xa⟩ := total one.1 (typed prod.fst sx).2
  obtain ⟨B,xb⟩ := total one.2 (typed prod.fst sx).2
  obtain ⟨C,yc⟩ := total two.1 (typed prod.snd sy).2
  obtain ⟨D,yd⟩ := total two.2 (typed prod.snd sy).2
  exact (codes _).mpr ⟨(typed prod.fst sx).1,x,y,A,B,C,D,sx,sy,xa,xb,yc,yd,
    mv.1 _ _ xa yc,mv.2 _ _ xb yd⟩

section
variable (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (left' : PairSide w a L W k i j c₀' p₀' q₀' e₀' priv₀' local₀')
    (right' : PairSide w a L W k i j c₁' p₁' q₁' e₁' priv₁' local₁')
    (one : OpenTypedChart w a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁)
    (two : OpenTypedChart w a I z o N X k i j c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' V₂ V₃)
    (cross : CrossBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' U₀ U₁)

include H trees chart ka ki ij left' right' one two cross

theorem CrossBanks.moveParam (gx : maps x w w) :
    ∃ y, maps y w w ∧ CrossMoves w a L W V₀ V₁ V₂ V₃ U₀ U₁ x y := by
  obtain ⟨A,xa⟩ := total one.graphs.1 gx
  obtain ⟨B,xb⟩ := total one.graphs.2 gx
  obtain ⟨ax,bx,ab⟩ := (one.exactRange A B).mp ⟨x,xa,xb⟩
  have ra := (chart.space _).mp ax
  have rb := (chart.space _).mp bx
  obtain ⟨C,rc,read⟩ := cross.left.diagram H trees ra
  obtain ⟨D,rd,read'⟩ := cross.right.diagram H trees rb
  have ac : DiagramMove w a L W U₀ A C := ⟨cross.left,ra,rc,(read C).mpr rfl⟩
  have bd : DiagramMove w a L W U₁ B D := ⟨cross.right,rb,rd,(read' D).mpr rfl⟩
  obtain ⟨y,yc,yd⟩ := (two.exactRange C D).mpr ⟨(chart.space _).mpr rc,(chart.space _).mpr rd,
    cross.transport H trees ka ki ij left' right' ac bd ab⟩
  exact ⟨y,(typed two.graphs.1 yc).1,
    fun _ _ xa' yc' => unique one.graphs.1 xa xa' ▸ unique two.graphs.1 yc yc' ▸ ac,
    fun _ _ xb' yd' => unique one.graphs.2 xb xb' ▸ unique two.graphs.2 yd yd' ▸ bd⟩

include num bank prod

theorem CrossCodes.spread (codes : CrossCodes w a L W u v V₀ V₁ V₂ V₃ U₀ U₁ P) :
    Spread w u P := by
  intro s x d sp sx dw
  obtain ⟨_,_,y,A,B,C,D,sx',sy,xa,xb,yc,yd,ac,bd⟩ := (codes _).mp sp
  cases unique prod.fst sx sx'
  obtain ⟨b,bw,f⟩ := ac.controls H trees num bank chart dw
  obtain ⟨c,cw,g⟩ := bd.controls H trees num bank chart dw
  obtain ⟨m,mw,bm,cm⟩ := jointLength H trees.nats bw cw
  obtain ⟨h,hw,mh,dh⟩ := jointLength H trees.nats mw dw
  refine ⟨h,hw,?_⟩
  intro x' gx' word
  obtain ⟨y',gy',mv⟩ := cross.moveParam H trees chart ka ki ij left' right' one two gx'
  obtain ⟨A',xa'⟩ := total one.graphs.1 gx'
  obtain ⟨B',xb'⟩ := total one.graphs.2 gx'
  obtain ⟨C',yc'⟩ := total two.graphs.1 gy'
  obtain ⟨D',yd'⟩ := total two.graphs.2 gy'
  have ac' := mv.1 _ _ xa' yc'
  have bd' := mv.2 _ _ xb' yd'
  have cc := f _ _ ac' (one.keep _ _ _ _ _ _ _ xa xb xa' xb' bw ((word.cut mh).cut bm)).1
  have dd := g _ _ bd' (one.keep _ _ _ _ _ _ _ xa xb xa' xb' cw ((word.cut mh).cut cm)).2
  obtain ⟨cx,dx,cd⟩ := (two.exactRange C' D').mp ⟨y',yc',yd'⟩
  obtain ⟨z,gz,yz,zc,zd⟩ := two.reopen _ _ _ _ _ _ yc yd cx dx cd dw cc dd
  obtain ⟨t,tx,tz⟩ := prod.pair x' z gx' gz
  exact ⟨t,(codes _).mpr ⟨(typed prod.fst tx).1,x',z,A',B',C',D',tx,tz,xa',xb',zc,zd,ac',bd'⟩,
    tx,(prod.prefixEq _ _ _ _ _ _ _ sx sy tx tz dw).mpr ⟨word.cut dh,yz⟩⟩

include left right

theorem CrossBanks.coupling :
    ∃ P, CrossCodes w a L W u v V₀ V₁ V₂ V₃ U₀ U₁ P ∧ ClosedCodes w P ∧
      (∀ x, maps x w w → ∃ s, s ∈ P ∧ val u s x) ∧ Spread w u P ∧ Spread w v P := by
  obtain ⟨P,codes⟩ := crossCodes H trees chart one.graphs two.graphs cross.left cross.right u v
  obtain ⟨U₂,U₃,inv,rev,rev'⟩ := cross.inverse H
  have swap := codes.swap H trees cross.left cross.right inv.left inv.right rev rev'
  refine ⟨P,codes,codes.closed H trees num bank chart prod one two cross.left cross.right,?_,
    codes.spread H trees num bank chart prod ka ki ij left' right' one two cross,
    swap.spread H trees num bank chart prod.swap ka ki ij left right two one inv⟩
  intro x gx
  obtain ⟨y,gy,mv⟩ := cross.moveParam H trees chart ka ki ij left' right' one two gx
  obtain ⟨s,sx,sy⟩ := prod.pair x y gx gy
  exact ⟨s,(codes.read prod one.graphs two.graphs sx sy).mpr mv,sx⟩

/-- Pull a residual test across a change of typed rosters. -/
theorem CrossBanks.transportTests (ad : AD w) (tests : RealTests w T) :
    ∃ A, RealTests w A ∧ ∀ x, maps x w w → Passes w A x →
      ∃ y, maps y w w ∧ Passes w T y ∧ CrossMoves w a L W V₀ V₁ V₂ V₃ U₀ U₁ x y := by
  obtain ⟨P,codes,closed,cover,first,last⟩ :=
    cross.coupling H trees num bank chart prod ka ki ij left right left' right' one two
  obtain ⟨A,ta,get⟩ := prod.spreadTests H trees.nats ad closed cover first last tests
  refine ⟨A,ta,?_⟩
  intro x gx pass
  obtain ⟨s,y,sp,sx,sy,ok⟩ := get x gx pass
  exact ⟨y,(typed prod.snd sy).2,ok,(codes.read prod one.graphs two.graphs sx sy).mp sp⟩

/-- Both projections are open on the graph of the prescribed moves. -/
theorem CrossBanks.openCharts :
    ∃ g h, OpenParam w g ∧ OpenParam w h ∧ ∀ x y,
      (∃ s, val g s x ∧ val h s y) ↔ maps x w w ∧ maps y w w ∧
        CrossMoves w a L W V₀ V₁ V₂ V₃ U₀ U₁ x y := by
  obtain ⟨P,codes,closed,cover,first,last⟩ :=
    cross.coupling H trees num bank chart prod ka ki ij left right left' right' one two
  obtain ⟨id',gid,_⟩ := idGraph (A := el w) (B := el w) H ⟨w,fun _ => Iff.rfl⟩ (fun _ h => h)
  obtain ⟨s,sp,_⟩ := cover id' gid
  have live : ∃ s, s ∈ P := ⟨s,sp⟩
  obtain ⟨f,gf,run,fix⟩ := greedyMap H trees.nats P
  obtain ⟨g,og,rg⟩ := first.project H trees.nats closed live prod.openProjection gf run
  obtain ⟨h,oh,rh⟩ := last.project H trees.nats closed live prod.swap.openProjection gf run
  refine ⟨g,h,og,oh,?_⟩
  intro x y
  constructor
  · rintro ⟨r,rx,ry⟩
    obtain ⟨t,rt,tx⟩ := (rg _ _).mp rx
    obtain ⟨t',rt',ty⟩ := (rh _ _).mp ry
    cases unique gf rt rt'
    have tp := closed.2 t (typed gf rt).2 (((run _ _).mp rt).2.approx H trees.nats closed.1 live)
    exact ⟨(typed prod.fst tx).2,(typed prod.snd ty).2,
      (codes.read prod one.graphs two.graphs tx ty).mp tp⟩
  rintro ⟨gx,gy,mv⟩
  obtain ⟨t,tx,ty⟩ := prod.pair x y gx gy
  have tt := fix t (typed prod.fst tx).1 ((codes.read prod one.graphs two.graphs tx ty).mpr mv)
  exact ⟨t,(rg _ _).mpr ⟨t,tt,tx⟩,(rh _ _).mpr ⟨t,tt,ty⟩⟩

/-- A linked pair yields simultaneous open windows about both of its parameters. -/
theorem CrossBanks.windows (gx : maps x w w) (gy : maps y w w) (dw : d ∈ w)
    (mv : CrossMoves w a L W V₀ V₁ V₂ V₃ U₀ U₁ x y) :
    ∃ g h, OpenParam w g ∧ OpenParam w h ∧ InsideWord g x d ∧ InsideWord h y d ∧
      ∀ r s t, val g r s → val h r t → CrossMoves w a L W V₀ V₁ V₂ V₃ U₀ U₁ s t := by
  obtain ⟨g,h,og,oh,read⟩ :=
    cross.openCharts H trees num bank chart prod ka ki ij left right left' right' one two
  obtain ⟨r,rx,ry⟩ := (read x y).mpr ⟨gx,gy,mv⟩
  obtain ⟨b,bw,f⟩ := og.continuous _ _ _ rx dw
  obtain ⟨c,cw,m⟩ := oh.continuous _ _ _ ry dw
  obtain ⟨l,lw,bl,cl⟩ := jointLength H trees.nats bw cw
  obtain ⟨q,oq,inside,_⟩ := wordCylinder H trees.nats (typed og.fn rx).1 lw
  obtain ⟨g',og',rg⟩ := oq.after H og
  obtain ⟨h',oh',rh⟩ := oq.after H oh
  refine ⟨g',h',og',oh',?_,?_,?_⟩
  · intro t u tu
    obtain ⟨s,ts,su⟩ := (rg _ _).mp tu
    exact f _ _ su ((inside t s ts).cut bl)
  · intro t u tu
    obtain ⟨s,ts,su⟩ := (rh _ _).mp tu
    exact m _ _ su ((inside t s ts).cut cl)
  intro r s t rs rt
  obtain ⟨b,rb,bs⟩ := (rg _ _).mp rs
  obtain ⟨c,rc,ct⟩ := (rh _ _).mp rt
  cases unique oq.fn rb rc
  exact ((read s t).mp ⟨b,bs,ct⟩).2.2

theorem CrossBanks.openFrom (gx : maps x w w) (dw : d ∈ w) :
    ∃ g h, OpenParam w g ∧ OpenParam w h ∧ InsideWord g x d ∧
      ∀ r s t, val g r s → val h r t → CrossMoves w a L W V₀ V₁ V₂ V₃ U₀ U₁ s t := by
  obtain ⟨y,gy,mv⟩ := cross.moveParam H trees chart ka ki ij left' right' one two gx
  obtain ⟨g,h,og,oh,ig,_,read⟩ :=
    cross.windows H trees num bank chart prod ka ki ij left right left' right' one two gx gy dw mv
  exact ⟨g,h,og,oh,ig,read⟩

theorem CrossBanks.openTo (gy : maps y w w) (dw : d ∈ w) :
    ∃ g h, OpenParam w g ∧ OpenParam w h ∧ InsideWord h y d ∧
      ∀ r s t, val g r s → val h r t → CrossMoves w a L W V₀ V₁ V₂ V₃ U₀ U₁ s t := by
  obtain ⟨U₂,U₃,inv,rev,rev'⟩ := cross.inverse H
  obtain ⟨x,gx,mv⟩ := inv.moveParam H trees chart ka ki ij left right two one gy
  have back : CrossMoves w a L W V₀ V₁ V₂ V₃ U₀ U₁ x y :=
    ⟨fun _ _ xa yc => (mv.1 _ _ yc xa).reverseOf H trees cross.left
      (fun i m n => (rev i n m).symm),
     fun _ _ xb yd => (mv.2 _ _ yd xb).reverseOf H trees cross.right
      (fun i m n => (rev' i n m).symm)⟩
  obtain ⟨g,h,og,oh,_,ih,read⟩ :=
    cross.windows H trees num bank chart prod ka ki ij left right left' right' one two gx gy dw back
  exact ⟨g,h,og,oh,ih,read⟩

end

#print axioms CrossCodes.read
#print axioms CrossBanks.moveParam
#print axioms CrossCodes.spread
#print axioms CrossBanks.coupling
#print axioms CrossBanks.transportTests
#print axioms CrossBanks.openCharts
#print axioms CrossBanks.windows
#print axioms CrossBanks.openFrom
#print axioms CrossBanks.openTo
end IU4102.Native
