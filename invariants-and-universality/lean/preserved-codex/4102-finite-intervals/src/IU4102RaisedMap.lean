import IU4102RaisedSlots
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


theorem UnionRoster.typedUnion (H : ZF V)
    {w a L C E Q I z o x y b d : V}
    (tw : tower w a L C E Q) (da : le d a) (bd : succ b d)
    (gx : RankedRoster w C d x) (r : UnionRoster w I z o x y) :
    row C d y := by
  refine (successorDiagramRow H tw da bd y).mpr (retype r.1 ?_)
  intro k p kp
  obtain ⟨_,_,_,t,_,it,jp⟩ := (r.2 k p).mp kp
  exact (typed ((successorDiagramRow H tw da bd t).mp (typed gx it).2) jp).2

theorem UnionRoster.contains (H : ZF V)
    {w a L C E Q I z o x y b d k t : V}
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (da : le d a) (bd : succ b d) (n : PairNumbering w I z o)
    (gx : RankedRoster w C d x) (r : UnionRoster w I z o x y) (kt : val x k t) :
    hit E b t y := by
  intro j p jp
  have rt := (successorDiagramRow H tw da bd t).mp (typed gx kt).2
  obtain ⟨l,lw,d'⟩ := n.encode k j (typed gx kt).1 (typed rt jp).1
  exact ⟨l,p,(r.2 l p).mpr ⟨lw,k,j,t,d',kt,jp⟩,
    (towerEquiv H tw lad ha (.inl (subOfLe ha da b (succMem bd)))).1 p (typed rt jp).2⟩

theorem unionMonotone (H : ZF V)
    {w a L C E Q I z o x y x' y' b d : V}
    (tw : tower w a L C E Q)
    (da : le d a) (bd : succ b d) (n : PairNumbering w I z o)
    (gx : RankedRoster w C d x) (gy : RankedRoster w C d y)
    (r : UnionRoster w I z o x x') (r' : UnionRoster w I z o y y')
    (p : hit E d x y) : hit E b x' y' := by
  intro k t kt
  obtain ⟨_,i,j,v,_,iv,jt⟩ := (r.2 k t).mp kt
  obtain ⟨l,u,lu,vu⟩ := p i v iv
  have gv := (successorDiagramRow H tw da bd v).mp (typed gx iv).2
  have gu := (successorDiagramRow H tw da bd u).mp (typed gy lu).2
  obtain ⟨m,s,ms,ts⟩ := ((successorRosterKernel H tw da bd gv gu).mp vu).1 j t jt
  obtain ⟨q,qw,d'⟩ := n.encode l m (typed gy lu).1 (typed gu ms).1
  exact ⟨q,s,(r'.2 q s).mpr ⟨qw,l,m,u,d',lu,ms⟩,ts⟩

def RaiseAt (w a L W C E B I z o i j f x U : V) : Prop :=
  ∃ y D s, UnionRoster w I z o x y ∧ val f y D ∧ RaisedSlots w C i f B j x s ∧
    SuccessorChange w a L W E B i j D s U

def raiseAtF (w a L W C E B I z o i j f x U : Nat) : F :=
  ex (ex (ex (both (unionRosterF (w+3) (I+3) (z+3) (o+3) (x+3) 2)
    (both (valF (f+3) 2 1) (both (raisedSlotsF (w+3) (C+3) (i+3) (f+3) (B+3) (j+3) (x+3) 0)
      (successorChangeF (w+3) (a+3) (L+3) (W+3) (E+3) (B+3) (i+3) (j+3) 1 0 (U+3)))))))

theorem raiseAtS (s : Nat → V) (w a L W C E B I z o i j f x U : Nat) :
    sat (raiseAtF w a L W C E B I z o i j f x U) s ↔
      RaiseAt (s w) (s a) (s L) (s W) (s C) (s E) (s B) (s I) (s z) (s o)
        (s i) (s j) (s f) (s x) (s U) := by
  simp only [raiseAtF,RaiseAt,exS,andS,unionRosterS,valS,raisedSlotsS,successorChangeS,push]

theorem FixedBank.raiseExists (H : ZF V)
    {w a L W C E Q P A G K M X B I z o i j f b d x : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (sj : succ j i) (da : le d a) (bd : succ b d)
    (n : PairNumbering w I z o) (gf : graph f (row C d) (el X)) (gx : RankedRoster w C d x) :
    ∃ U, U ∈ X ∧ ∀ V', RaiseAt w a L W C E B I z o i j f x V' ↔ V' = U := by
  have rg : graph x (el w) (fun t => graph t (el w) (row C b)) :=
    retype gx fun _ t p => (successorDiagramRow H tw da bd t).mp (typed gx p).2
  obtain ⟨y,gy,ey⟩ := unionRosterExists H n rg
  obtain ⟨D,yd⟩ := total gf ((successorDiagramRow H tw da bd y).mpr gy)
  obtain ⟨s,es⟩ := h.raisedSlotsExist H ha tw ia sj gf gx
  have slots := (es s).mpr rfl
  obtain ⟨U,ux,eu⟩ := h.successorChangeExists H hw ha lad ia sj (typed gf yd).2 slots.1
  refine ⟨U,ux,fun V' => ⟨?_,fun e => ⟨y,D,s,(ey y).mpr rfl,yd,slots,(eu V').mpr e⟩⟩⟩
  rintro ⟨y',D',s',r',yd',slots',ch⟩
  have e₁ := (ey y').mp r'
  have e₂ := (es s').mp slots'
  subst y'; subst s'
  exact (eu V').mp ((unique gf yd' yd) ▸ ch)

end IU4102.Native
