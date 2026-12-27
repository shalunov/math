import IU4102CleanData
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

structure ReadPast (w C i R : V) : Prop where
  family : fam R (el i)
  typedRows : ∀ j f, val R j f → RankedRoster w C j f

theorem evaluationPast {w a L W C A G K M P D J i R : V}
    (ha : ord a) (ia : i ∈ a) (eval : RawEvaluation w C a L W A G K M P D J)
    (pr : past J i R) : ReadPast w C i R := by
  have eq : (fun k : V => k ∈ i ∧ el a k) = el i :=
    funext fun k => propext (and_iff_left_of_imp fun ki => ha.1 i ia k ki)
  refine ⟨eq ▸ familyPast eval.1 pr,?_⟩
  intro j f v
  have h := ((valPast pr).mp v).2
  exact (eval.2 j f (typed eval.1 h).1 h).choose_spec.2.1

theorem fixedSuccessorKernel (H : ZF V)
    {w a L W C E Q A G K M P i j R f f' D D' S S' k l x y U V' : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (b : FixedHardware w a L C E W P A G K M)
    (ia : i ∈ a) (sj : succ j i) (pr : ReadPast w C i R)
    (rd : RawAddressData w a D) (rd' : RawAddressData w a D')
    (left : RawSuccessorAt w C A G K M P D i j R f)
    (right : RawSuccessorAt w C A G K M P D' i j R f')
    (is' : val D i S) (it : val D' i S') (ku : val S k U) (lv : val S' l V')
    (kx : val f k x) (ly : val f' l y) :
    ∃ prev p, val R j prev ∧ val P i p ∧
      (rel E i x y ↔ SelectedMatch E j U V' prev prev ∧ SelectedMatch E j V' U prev prev ∧
        ParentKernel E p R R k l) := by
  obtain ⟨p,d,r,g,h,c,ip,id',jr,jg,jh,jc,hf⟩ := left
  obtain ⟨q,d',r',g',h',c',iq,id'',jr',jg',jh',jc',hf'⟩ := right
  have ep := unique b.layout.parents iq ip
  have ed := unique rd.family id' is'
  have et := unique rd'.family id'' it
  have er := unique pr.family jr' jr
  have eg := unique b.first jg' jg
  have eh := unique b.second jh' jh
  have ec := unique b.defaults jc' jc
  subst q; subst d; subst d'; subst r'; subst g'; subst h'; subst c'
  have one (r s n m : V) (u : ParentCoord p k r n) (v : ParentCoord p l s m) : r = s :=
    physicalParentRank H lad b.spaced ((b.parents i p k r n ip).mp u)
      ((b.parents i p l s m ip).mp v)
  have gr := pr.typedRows j r jr
  exact ⟨r,p,jr,ip,actualSuccessorSlotKernel H hw ha lad tw (.inl ia) sj b.defaults b.codes
    b.reads (b.layout.plan i j p ip sj) pr.family pr.family pr.typedRows pr.typedRows one
    (b.tags j g h jg jh) (rd.successor i j S is' sj) (rd'.successor i j S' it sj) gr gr
    ku lv ((hf.2 k x).mp kx).2 ((hf'.2 l y).mp ly).2⟩

def Collision (E J i : V) : Prop :=
  ∃ f k l x y, val J i f ∧ val f k x ∧ val f l y ∧ rel E i x y ∧ k ≠ l

def collisionF (E J i : Nat) : F :=
  ex <| ex <| ex <| ex <| ex <| both (valF (J+5) (i+5) 4) <|
    both (valF 4 3 1) <| both (valF 4 2 0) <| both (relF (E+5) (i+5) 1 0) (.imp (.eq 3 2) .bot)

theorem collisionS (s : Nat → V) (E J i : Nat) :
    sat (collisionF E J i) s ↔ Collision (s E) (s J) (s i) := by
  simp only [collisionF,Collision,exS,andS,valS,relS,sat,push,Ne,Not]

theorem cleanEvaluation (H : ZF V) {w a L W C E Q A G K M P D J : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (b : FixedHardware w a L C E W P A G K M)
    (clean : CleanData w a D) (ev : RawEvaluation w C a L W A G K M P D J) :
    ∀ i f, val J i f → DistinctNodes E i f := by
  obtain ⟨Bad,bad⟩ := sep H a (Collision E J) (collisionF 1 2 0)
    (push E fun _ => J) (by intros; simp only [collisionS,push])
  have no : void Bad := by
    apply Classical.byContradiction
    intro h
    obtain ⟨i,ib,least⟩ := H.2.1 Bad h
    obtain ⟨ia,f,k,l,x,y,if',kx,ly,xy,ne⟩ := (bad i).mp ib
    obtain ⟨R,r,rf,st⟩ := ev.2 i f ia if'
    have past' := evaluationPast ha ia ev r
    have earlier (j t : V) (jt : val R j t) : DistinctNodes E j t := by
      obtain ⟨ji,v⟩ := (valPast r).mp jt
      intro m n u v' mu nv uv
      exact Classical.byContradiction fun neq =>
        least j ji ((bad j).mpr ⟨ha.1 i ia j ji,t,m,n,u,v',v,mu,nv,uv,neq⟩)
    apply ne
    rcases st with ⟨e,_⟩|⟨_,⟨zi,df⟩|⟨j,sj,step⟩|⟨li,paths,ip,out⟩⟩
    · exact (noSelfMem H a (e ▸ ia)).elim
    · have e := ((rankZeroEquality H tw (.inl ia) zi).mp xy).2.2
      exact (clean.2 i f df).1 zi k l x kx (e.symm ▸ ly)
    · obtain ⟨S,is'⟩ := total clean.1.family ia
      have gs := clean.1.successor i j S is' sj
      have masks := (clean.2 i S is').2.1 ⟨j,sj⟩
      obtain ⟨U,ku⟩ := total gs (typed rf kx).1
      obtain ⟨V',lv⟩ := total gs (typed rf ly).1
      obtain ⟨t,_,jt,_,ker⟩ := fixedSuccessorKernel H hw ha lad tw b ia sj past' clean.1 clean.1
        step step is' is' ku lv kx ly
      obtain ⟨u,ku'⟩ := total (past'.typedRows j t jt) (typed rf kx).1
      obtain ⟨m,v,mv,mv',uv⟩ := (ker.mp xy).1 k u ((masks k U ku k).mpr (.inl rfl)) ku'
      exact (earlier j t jt k m u v ku' mv' uv).trans (((masks l V' lv m).mp mv).elim id id)
    · obtain ⟨_,p,kp,op⟩ := (out.2 k x).mp kx
      obtain ⟨_,q,lq,oq⟩ := (out.2 l y).mp ly
      have gp := clean.1.limit i paths ip li
      have e := (fixedLimitPathExact H hw ha lad tw ia li past'.family past'.typedRows b.words
        (b.layout.omegaSlots i ia li) (fun _ j t _ jt => earlier j t jt)
        (typed gp kp).2 (typed gp lq).2 op oq).mp xy
      exact (clean.2 i paths ip).2.2 li k l p kp (e.symm ▸ lq)
  intro i f v k l x y kx ly xy
  exact Classical.byContradiction fun ne =>
    no i ((bad i).mpr ⟨(typed ev.1 v).1,f,k,l,x,y,v,kx,ly,xy,ne⟩)

/-- A single physical point gives good prefixes simultaneously for
all cuts of the given height, with no enumerations chosen across cuts. -/
theorem FixedBank.goodPoint (H : ZF V) {w a L W C E Q A G K M P X B : V}
    (b : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) :
    ∃ D J, D ∈ X ∧ val B D J ∧ ∀ i f, val J i f → DistinctNodes E i f := by
  obtain ⟨D,c⟩ := cleanDataExists H hw a
  have dx := (b.raw D).mpr c.1
  obtain ⟨J,dj⟩ := total b.family dx
  exact ⟨D,J,dx,dj,cleanEvaluation H hw ha lad tw b.toFixedHardware c ((b.eval D J).mp dj).2⟩

end IU4102.Native
