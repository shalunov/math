import IU4102GraphArrays
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


theorem AlignedAt.next (H : ZF V)
    {w a L C E Q Z B i b d : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (tw : tower w a L C E Q) (da : le d a) (bd : succ b d)
    (s : AlignedAt w Z C B E i b) : AlignedAt w Z C B E i d := by
  obtain ⟨m,gm,em⟩ := s
  let P := fun D k y => ∃ g x, val m D g ∧ val g k x ∧ ConstantRead w x y
  obtain ⟨n,gn,en⟩ := codedBank (Z := Z) (w := w) (T := row C d) H P
    (ex (ex (both (valF 5 4 1) (both (valF 1 3 0) (constantReadF 6 0 2)))))
    (push m fun _ => w) (by intros; simp only [P,exS,andS,valS,constantReadS,push]) (by
      intro D k dz kw
      obtain ⟨g,dg⟩ := total gm dz
      obtain ⟨x,kx⟩ := total (typed gm dg).2 kw
      obtain ⟨y,ey⟩ := constantReadExists H w x
      refine ⟨y,(successorDiagramRow H tw da bd y).mpr
        (constantReadType ((ey y).mpr rfl) (typed (typed gm dg).2 kx).2),
        fun z => ⟨?_,fun e => ⟨g,x,dg,kx,(ey z).mpr e⟩⟩⟩
      rintro ⟨f,t,df,kt,ct⟩
      have e := unique gm df dg
      subst f
      exact (ey z).mp ((unique (typed gm dg).2 kt kx) ▸ ct))
  refine ⟨n,gn,?_⟩
  intro D U J T f g r t k l x y p q dj ut jf tg dr us kx ly kp lq
  obtain ⟨v,z,dv,kz,cp⟩ := en D r k p dr kp
  obtain ⟨v',z',uv,lz,cq⟩ := en U t l q us lq
  exact (em D U J T f g v v' k l x y z z' dj ut jf tg dv uv kx ly kz lz).trans
    (constantReadReflect H hw ha lad tw da bd (typed (typed gm dv).2 kz).2
      (typed (typed gm uv).2 lz).2 cp cq).symm

def ParentAligned (B E p i b m : V) : Prop :=
  ∀ D U J T R S f g k l x y, val B D J → val B U T → past J i R → past T i S →
    val m D f → val m U g → val f k x → val g l y → (ParentKernel E p R S k l ↔ rel E b x y)

theorem FixedBank.parentAligned (H : ZF V)
    {w a L W C E Q P A G K M X B Z i j p b : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ij : succ j i) (ip : val P i p) (ba : le b a)
    (prior : ∀ r, le r j → AlignedAt w Z C B E r b) :
    ∃ m, SlotMap w Z C b m ∧ ParentAligned B E p i b m := by
  have pl := h.layout.plan i j p ip ij
  by_cases par : ∃ k r n, ParentCoord p k r n
  · obtain ⟨k,r,n,kr⟩ := par
    obtain ⟨m,gm,em⟩ := prior r (pl.typed k r n kr).2.1
    obtain ⟨t,q,_,_,_,_,⟨l,la,tw',qw,sq,lt,lq⟩,_⟩ := (h.parents i p k r n ip).mp kr
    let item := fun D u x => ∃ g v, val m D g ∧ ParentCoord p u r v ∧ val g v x
    obtain ⟨s,gs,es⟩ := codedBank (Z := Z) (w := w) (T := row C b) H item
      (ex (ex (both (valF 5 4 1) (both (parentCoordF 6 3 7 0) (valF 1 0 2)))))
      (push m (push p fun _ => r)) (by intros; simp only [item,exS,andS,valS,parentCoordS,push]) (by
        intro D u dz uw
        obtain ⟨g,dg⟩ := total gm dz
        obtain ⟨v,uv⟩ := physicalParentAtChild H hw h.words la tw' qw sq lt lq uw
        have pv := (h.parents i p u r v ip).mpr uv
        obtain ⟨x,vx⟩ := total (typed gm dg).2 (pl.typed u r v pv).2.2
        refine ⟨x,(typed (typed gm dg).2 vx).2,fun y =>
          ⟨?_,fun e => ⟨g,v,dg,pv,e.symm ▸ vx⟩⟩⟩
        rintro ⟨g',v',dg',pv',vy⟩
        have e := unique gm dg' dg
        have e' := (pl.unique u r v' r v pv' pv).2
        subst g'; subst v'
        exact unique (typed gm dg).2 vy vx)
    refine ⟨s,gs,?_⟩
    intro D U J T R S f g u v x y dj ut pr ps df ug ux vy
    obtain ⟨F₀,c,dF,uc,cx⟩ := es D f u x df ux
    obtain ⟨F₁,d,uF,vd,dy⟩ := es U g v y ug vy
    have ri := (ij r).mpr (pl.typed k r n kr).2.1
    have ia := (typed h.layout.parents ip).1.1
    have ra := ha.1 i ia r ri
    obtain ⟨f',jf⟩ := total ((h.eval D J).mp dj).2.1 ra
    obtain ⟨g',tg⟩ := total ((h.eval U T).mp ut).2.1 ra
    obtain ⟨x',cx'⟩ := total (h.typedAt dj jf) (pl.typed u r c uc).2.2
    obtain ⟨y',dy'⟩ := total (h.typedAt ut tg) (pl.typed v r d vd).2.2
    have px : HistoryParent p R u r x' := ⟨c,f',uc,(valPast pr).mpr ⟨ri,jf⟩,cx'⟩
    have py : HistoryParent p S v r y' := ⟨d,g',vd,(valPast ps).mpr ⟨ri,tg⟩,dy'⟩
    have rp := evaluationPast ha ia ((h.eval D J).mp dj).2 pr
    have sp := evaluationPast ha ia ((h.eval U T).mp ut).2 ps
    refine Iff.trans ?_ (em D U J T f' g' F₀ F₁ c d x' y' x y dj ut jf tg dF uF cx' dy' cx dy)
    refine ⟨?_,fun e => .inr ⟨r,x',y',px,py,e⟩⟩
    rintro (⟨no,_⟩|⟨r',x₀,y₀,pp,qq,e⟩)
    · exact (no ⟨r,c,uc⟩).elim
    · obtain ⟨er,ex'⟩ := historyParentUnique pl rp.family rp.typedRows pp px
      obtain ⟨_,ey⟩ := historyParentUnique pl sp.family sp.typedRows qq py
      exact er ▸ ex' ▸ ey ▸ e
  · obtain ⟨x,bx⟩ := total h.defaults ba
    obtain ⟨f,gf,ef⟩ := constantGraph (A := el w) (B := row C b) H ⟨w,fun _ => Iff.rfl⟩ (h.codes b x bx)
    obtain ⟨m,gm,em⟩ := constantGraph (A := el Z) (B := fun g => RankedRoster w C b g)
      H ⟨Z,fun _ => Iff.rfl⟩ gf
    refine ⟨m,gm,?_⟩
    intro D U J T R S s t k l u v _ _ _ _ ds ut ku lv
    have e := ((em D s).mp ds).2
    have e' := ((em U t).mp ut).2
    subst s; subst t
    have eu := ((ef k u).mp ku).2
    have ev := ((ef l v).mp lv).2
    subst u; subst v
    exact ⟨fun _ => (towerEquiv H tw lad ha ba).1 x (h.codes b x bx),fun _ =>
      .inl ⟨fun ⟨r,n,b⟩ => par ⟨k,r,n,b⟩,fun ⟨r,n,b⟩ => par ⟨l,r,n,b⟩⟩⟩

end IU4102.Native
