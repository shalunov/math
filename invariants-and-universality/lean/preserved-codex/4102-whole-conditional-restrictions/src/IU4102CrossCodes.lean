import IU4102CrossBanks
import IU4102SlidingWindows
import IU4102EqualAtLimit
import IU4102JointLiftTests
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p e u v U U' D T d V₀ V₁ V₂ V₃ U₀ U₁ U₂ U₃ P : V}
variable {k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' : V}

theorem DiagramMove.reverseOf (H : ZF V) (trees : AddressTrees w a L W)
    (inv : TreeAction w a L W U') (rev : ∀ i m n, rel U' i m n ↔ rel U i n m)
    (mv : DiagramMove w a L W U D T) : DiagramMove w a L W U' T D :=
  ⟨inv,mv.target,mv.source,mv.per.diagramReverse H inv rev trees mv.source mv.target mv.acts⟩

theorem DiagramMove.controls (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mv : DiagramMove w a L W U D T) (dw : d ∈ w) :
    ∃ b, b ∈ w ∧ ∀ D' T', DiagramMove w a L W U D' T' →
      Near w I z o N b D D' → Near w I z o N d T T' := by
  have hw := trees.nats
  obtain ⟨f,gf⟩ := liftGraph H num bank mv.per trees
  have op := gf.isOpen H num bank mv.per trees
  have lift (x y A B : V) (xy : val f x y) (xa : val p x A) (move : DiagramMove w a L W U A B) :
      val p y B := by
    obtain ⟨B',yb'⟩ := total chart.fn (typed gf.fn xy).2
    have step := ((gf.read x y).mp xy).2.diagram H num bank trees mv.per chart xa yb'
    obtain ⟨_,_,eq⟩ := mv.per.diagram H trees move.source
    exact ((eq B').mp step.acts).trans ((eq B).mp move.acts).symm ▸ yb'
  obtain ⟨x,xd⟩ := chart.onto H hw num bank D ((chart.space D).mpr mv.source)
  obtain ⟨y,xy⟩ := total gf.fn (typed chart.fn xd).1
  obtain ⟨b,bw,ctrl⟩ := op.continuous x y d xy dw
  refine ⟨b,bw,?_⟩
  intro D' T' new close
  obtain ⟨x',xd',xx'⟩ := (chart.openCylinder H hw num bank xd
    ((chart.space _).mpr new.source) b).mp close
  obtain ⟨y',xy'⟩ := total gf.fn (typed chart.fn xd').1
  exact (chart.openCylinder H hw num bank (lift _ _ _ _ xy xd mv)
    ((chart.space _).mpr new.target) d).mpr ⟨y',lift _ _ _ _ xy' xd' new,ctrl _ _ xy' xx'⟩

theorem TreeAction.closedMove (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (act : TreeAction w a L W U)
    (dx : D ∈ X) (tx : T ∈ X)
    (approx : ∀ b d, b ∈ w → d ∈ w → ∃ D' T', DiagramMove w a L W U D' T' ∧
      Near w I z o N b D D' ∧ Near w I z o N d T T') :
    DiagramMove w a L W U D T := by
  have rd := (chart.space _).mp dx
  have rt := (chart.space _).mp tx
  obtain ⟨Y,ry,read⟩ := act.diagram H trees rd
  have mv : DiagramMove w a L W U D Y := ⟨act,rd,ry,(read Y).mpr rfl⟩
  refine ⟨act,rd,rt,(read T).mpr ?_⟩
  apply graphValUnique H rt.family ry.family
  intro l f
  by_cases la : l ∈ a
  · refine chart.equalAtLimit H trees.nats num bank la tx ((chart.space Y).mpr ry) ?_ f
    intro d dw
    obtain ⟨b,bw,get⟩ := mv.controls H trees num bank chart dw
    obtain ⟨D',T',step,nd,nt⟩ := approx b d bw dw
    have xt := (chart.space T').mpr step.target
    exact ⟨T',T',xt,xt,nt.symm,(get _ _ step nd).symm,fun _ => Iff.rfl⟩
  exact iff_of_false (fun h => la (typed rt.family h).1) (fun h => la (typed ry.family h).1)

/-- A pair of chart parameters whose outputs correspond under the two fixed actions. -/
def CrossCodes (w a L W u v V₀ V₁ V₂ V₃ U₀ U₁ P : V) : Prop :=
  ∀ s, s ∈ P ↔ maps s w w ∧ ∃ x y A B C D, val u s x ∧ val v s y ∧
    val V₀ x A ∧ val V₁ x B ∧ val V₂ y C ∧ val V₃ y D ∧
    DiagramMove w a L W U₀ A C ∧ DiagramMove w a L W U₁ B D

theorem crossCodes (H : ZF V) (trees : AddressTrees w a L W)
    (chart : PhysicalChart w a I z o N X p) (one : RawChart w X V₀ V₁)
    (two : RawChart w X V₂ V₃) (l : TreeAction w a L W U₀) (r : TreeAction w a L W U₁)
    (u v : V) : ∃ P, CrossCodes w a L W u v V₀ V₁ V₂ V₃ U₀ U₁ P := by
  obtain ⟨S,gs⟩ := graphSpace H w w
  obtain ⟨f,_,_,_,rf⟩ := l.fullRange H trees chart.space
  obtain ⟨g,_,_,_,rg⟩ := r.fullRange H trees chart.space
  obtain ⟨P,ep⟩ := sep H S (fun s => ∃ x y A B C D, val u s x ∧ val v s y ∧
    val V₀ x A ∧ val V₁ x B ∧ val V₂ y C ∧ val V₃ y D ∧ val f A C ∧ val g B D)
    (ex (ex (ex (ex (ex (ex (both (valF 7 6 5) (both (valF 8 6 4)
      (both (valF 9 5 3) (both (valF 10 5 2) (both (valF 11 4 1) (both (valF 12 4 0)
      (both (valF 13 3 1) (valF 14 2 0))))))))))))))
    (push u (push v (push V₀ (push V₁ (push V₂ (push V₃ (push f fun _ => g)))))))
    (by intro; simp only [exS,andS,valS,push])
  refine ⟨P,fun s => (ep s).trans (and_congr (gs s) ?_)⟩
  constructor
  · rintro ⟨x,y,A,B,C,D,sx,sy,xa,xb,yc,yd,ac,bd⟩
    obtain ⟨ax,m⟩ := (rf A C).mp ac
    obtain ⟨bx,n⟩ := (rg B D).mp bd
    exact ⟨x,y,A,B,C,D,sx,sy,xa,xb,yc,yd,
      ⟨l,(chart.space _).mp ax,(chart.space _).mp (typed two.1 yc).2,m⟩,
      ⟨r,(chart.space _).mp bx,(chart.space _).mp (typed two.2 yd).2,n⟩⟩
  rintro ⟨x,y,A,B,C,D,sx,sy,xa,xb,yc,yd,ac,bd⟩
  exact ⟨x,y,A,B,C,D,sx,sy,xa,xb,yc,yd,(rf A C).mpr ⟨(typed one.1 xa).2,ac.acts⟩,
    (rg B D).mpr ⟨(typed one.2 xb).2,bd.acts⟩⟩

theorem CrossCodes.swap (H : ZF V) (trees : AddressTrees w a L W)
    (l : TreeAction w a L W U₀) (r : TreeAction w a L W U₁)
    (l' : TreeAction w a L W U₂) (r' : TreeAction w a L W U₃)
    (rev : ∀ i m n, rel U₂ i m n ↔ rel U₀ i n m) (rev' : ∀ i m n, rel U₃ i m n ↔ rel U₁ i n m)
    (codes : CrossCodes w a L W u v V₀ V₁ V₂ V₃ U₀ U₁ P) :
    CrossCodes w a L W v u V₂ V₃ V₀ V₁ U₂ U₃ P := by
  intro t
  rw [codes]
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨x,y,A,B,C,D,sx,sy,xa,xb,yc,yd,ac,bd⟩
  · exact ⟨y,x,C,D,A,B,sy,sx,yc,yd,xa,xb,ac.reverseOf H trees l' rev,bd.reverseOf H trees r' rev'⟩
  exact ⟨y,x,C,D,A,B,sy,sx,yc,yd,xa,xb,ac.reverseOf H trees l (fun i m n => (rev i n m).symm),
    bd.reverseOf H trees r (fun i m n => (rev' i n m).symm)⟩

theorem CrossCodes.closed (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (one : OpenTypedChart w a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁)
    (two : OpenTypedChart w a I z o N X k i j c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' V₂ V₃)
    (l : TreeAction w a L W U₀) (r : TreeAction w a L W U₁)
    (codes : CrossCodes w a L W u v V₀ V₁ V₂ V₃ U₀ U₁ P) :
    ClosedCodes w P := by
  refine ⟨fun s sp => ((codes _).mp sp).1,?_⟩
  intro s gs approx
  obtain ⟨x,sx⟩ := total prod.fst gs
  obtain ⟨y,sy⟩ := total prod.snd gs
  obtain ⟨A,xa⟩ := total one.graphs.1 (typed prod.fst sx).2
  obtain ⟨B,xb⟩ := total one.graphs.2 (typed prod.fst sx).2
  obtain ⟨C,yc⟩ := total two.graphs.1 (typed prod.snd sy).2
  obtain ⟨D,yd⟩ := total two.graphs.2 (typed prod.snd sy).2
  have near (b d : V) (bw : b ∈ w) (dw : d ∈ w) : ∃ A' B' C' D',
      DiagramMove w a L W U₀ A' C' ∧ DiagramMove w a L W U₁ B' D' ∧
      Near w I z o N b A A' ∧ Near w I z o N b B B' ∧
      Near w I z o N d C C' ∧ Near w I z o N d D D' := by
    obtain ⟨h,hw,bh,dh⟩ := jointLength H trees.nats bw dw
    obtain ⟨t,tp,word⟩ := approx h hw
    obtain ⟨_,x',y',A',B',C',D',tx,ty,xa',xb',yc',yd',ac,bd⟩ := (codes _).mp tp
    obtain ⟨xx',yy'⟩ := (prod.prefixEq _ _ _ _ _ _ _ sx sy tx ty hw).mp word.symm
    obtain ⟨u₀,u₁⟩ := one.keep _ _ _ _ _ _ _ xa xb xa' xb' bw (xx'.cut bh)
    exact ⟨A',B',C',D',ac,bd,u₀,u₁,two.keep _ _ _ _ _ _ _ yc yd yc' yd' dw (yy'.cut dh)⟩
  refine (codes _).mpr ⟨gs,x,y,A,B,C,D,sx,sy,xa,xb,yc,yd,
    l.closedMove H trees num bank chart (typed one.graphs.1 xa).2 (typed two.graphs.1 yc).2 ?_,
    r.closedMove H trees num bank chart (typed one.graphs.2 xb).2 (typed two.graphs.2 yd).2 ?_⟩
  · intro b d bw dw
    obtain ⟨A',_,C',_,ac,_,aa',_,cc',_⟩ := near b d bw dw
    exact ⟨A',C',ac,aa',cc'⟩
  intro b d bw dw
  obtain ⟨_,B',_,D',_,bd,_,bb',_,dd'⟩ := near b d bw dw
  exact ⟨B',D',bd,bb',dd'⟩

#print axioms DiagramMove.reverseOf
#print axioms DiagramMove.controls
#print axioms TreeAction.closedMove
#print axioms crossCodes
#print axioms CrossCodes.swap
#print axioms CrossCodes.closed
end IU4102.Native
