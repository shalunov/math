import IU4102PreparedSplitPair
import IU4102TailBijection
import IU4102PairCells
import IU4102NativeTraceBlock

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M) {D₀ d t i v U U' Y Z J J' : M.obj}

theorem node_value (ia : M.mem i s.P.a) (dj : IU4102.val s.B d J) (tj : IU4102.val s.B t J')
    (k l : N M) :
    SameNode s.E J J' i k.v l.v ↔ valueClass s.B s.C s.E d i k = valueClass s.B s.C s.E t i l := by
  obtain ⟨A,G,K,R,_,_,_,diag⟩ := s.diagram
  have r : ReadDiagrams M.omega s.P.a s.L s.W s.T A G K R s.C s.E s.Q s.P.X s.B d t J J' :=
    ⟨diag.toFixedBank,s.P.hw,s.trees.height,s.trees.ladders,s.tower,dj,tj⟩
  obtain ⟨f,df⟩ := IU4103.total r.leval.1 ia
  obtain ⟨g,tg⟩ := IU4103.total r.swap.leval.1 ia
  exact (r.readNode df tg (legal_read_old (r.bank.typedAt dj df) k.ok)
    (legal_read_old (r.bank.typedAt tj tg) l.ok)).trans (bank_compare s ia dj tj df tg k l)

theorem moved_value (move : DiagramMove M.omega s.P.a s.L s.W U d Y)
    {k l : N M} (kl : IU4102.rel U i k.v l.v) :
    valueClass s.B s.C s.E d i k = valueClass s.B s.C s.E Y i l := by
  obtain ⟨A,G,K,R,_,_,_,diag⟩ := s.diagram
  obtain ⟨J,dj⟩ := IU4103.total diag.family ((diag.raw d).mpr move.source)
  obtain ⟨J',yj⟩ := IU4103.total diag.family ((diag.raw Y).mpr move.target)
  have r : ReadDiagrams M.omega s.P.a s.L s.W s.T A G K R s.C s.E s.Q s.P.X s.B d Y J J' :=
    ⟨diag.toFixedBank,s.P.hw,s.trees.height,s.trees.ladders,s.tower,dj,yj⟩
  exact (node_value s (move.per.types kl).1 dj yj k l).mp (r.allAligned s.P.H move.per move.acts kl)

theorem simple_of_distinct (dj : IU4102.val s.B d J)
    (one : ∀ i, M.mem i s.P.a → ∀ k l : N M,
      valueClass s.B s.C s.E d i k = valueClass s.B s.C s.E d i l → k = l) :
    SimplePrefix s.E J s.P.a := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  intro i ia f jf k l x y kx ly rel
  have g := diag.toFixedBank.typedAt dj jf
  let u : N M := ⟨k,(IU4103.typed g kx).1⟩
  let w : N M := ⟨l,(IU4103.typed g ly).1⟩
  exact congrArg N.v (one i ia u w ((node_value s ia dj dj u w).mp ⟨f,f,x,y,jf,jf,kx,ly,rel⟩))

theorem prepared_simple (act : Actual s h D₀) (hd : M.mem d s.P.X)
    (dj : IU4102.val s.B (prepared (bookOf s h) d) J) : SimplePrefix s.E J s.P.a :=
  simple_of_distinct s dj (fun _ ia _ _ => distinct s h act hd ia)

theorem moved_simple (act : Actual s h D₀) (hd : M.mem d s.P.X)
    (move : DiagramMove M.omega s.P.a s.L s.W U (prepared (bookOf s h) d) Y)
    (yj : IU4102.val s.B Y J) : SimplePrefix s.E J s.P.a := by
  apply simple_of_distinct s yj
  intro i ia k l eq
  obtain ⟨a,ak⟩ := move.per.ontoAt ia k.ok
  obtain ⟨b,bl⟩ := move.per.ontoAt ia l.ok
  let x : N M := ⟨a,(move.per.types ak).2.1⟩
  let y : N M := ⟨b,(move.per.types bl).2.1⟩
  have e := distinct s h act hd ia (k:=x) (l:=y)
    ((moved_value s move (k:=x) (l:=k) ak).trans
      (eq.trans (moved_value s move (k:=y) (l:=l) bl).symm))
  have ab : a = b := congrArg N.v e
  exact N.ext (move.per.single (ab ▸ ak) bl)

theorem prepared_below (act : Actual s h D₀) (e : Earlier s h d t v) :
    IU4102.meet s.J v (prepared (bookOf s h) d) (prepared (bookOf s h) t) := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have prep := prepared_mem _ (native_data s h act).2
  intro i iv
  have ia := s.trees.height.1 v e.here i iv
  have ov := IU4101.leOrd s.trees.height (.inl e.here)
  have cover {x y : M.obj} (p : Earlier s h x y v) :
      Covered s.B s.C s.E (prepared (bookOf s h) x) (prepared (bookOf s h) y) i := by
    intro k
    have sub : Below (bookOf s h) x y i := fun j ji => p.below j (ov.1 _ iv _ ji)
    obtain ⟨l,same⟩ := (matched_iff s h p.right ia sub k act).mpr
      ((onShared_iff _).mpr fun j _ => p.below i iv ▸ present _ _ _ _ j)
    exact ⟨l,(p.old i iv k l).mp same⟩
  exact (physical_rank_iff (P:=s.P) diag s.tower s.trees (prep d) (prep t) ia).mpr
    ⟨cover e,cover (swap_earlier s h e)⟩

theorem align (act : Actual s h D₀) (e : Earlier s h d t v) :
    ∃ U U' Y Z,
      DiagramMove M.omega s.P.a s.L s.W U (prepared (bookOf s h) d) Y ∧
      DiagramMove M.omega s.P.a s.L s.W U' (prepared (bookOf s h) t) Z ∧ RawBelow Y Z v := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have prep := prepared_mem _ (native_data s h act).2
  obtain ⟨J,dj⟩ := IU4103.total diag.family (prep d)
  obtain ⟨J',tj⟩ := IU4103.total diag.family (prep t)
  have sub := s.trees.height.1 v e.here
  obtain ⟨_,U',r,_,_,per,_,_,gr,_,_,rd,carry⟩ :=
    diag.tailBijection s.P.H s.P.hw s.trees.height s.trees.ladders s.tower s.zero s.allocation
      e.here tj dj (fun i iv => prepared_simple s h act e.right tj i (sub i iv))
      (fun i iv => prepared_simple s h act e.left dj i (sub i iv))
      (prepared_below s h act (swap_earlier s h e))
  obtain ⟨Z,tz⟩ := IU4103.total gr (prep t)
  obtain ⟨U,idper,fixed⟩ := identityAction s.P.H M.omega s.P.a s.L s.W
  exact ⟨U,U',_,Z,identityActualDiagram s.P.H s.trees idper fixed ((diag.raw _).mp (prep d)),
    ⟨per,(diag.raw _).mp (prep t),(diag.raw _).mp (IU4103.typed gr tz).2,((rd _ _).mp tz).2⟩,
    ((carry _ _ tz).2.mp (fun _ _ _ => Iff.rfl))⟩

/-- At the first split, matched nodes over a literal common prefix
have identical physical parents and identical raw payloads. -/
theorem moved_match (act : Actual s h D₀) (e : Earlier s h d t v)
    (one : DiagramMove M.omega s.P.a s.L s.W U (prepared (bookOf s h) d) Y)
    (two : DiagramMove M.omega s.P.a s.L s.W U' (prepared (bookOf s h) t) Z)
    (pre : RawBelow Y Z v) {k l : N M} {m n : M.obj}
    (km : IU4102.rel U v k.v m) (ln : IU4102.rel U' v l.v n)
    (match' : SameView (bookOf s h) d t v k l) :
    Siblings M.omega s.P.a s.L s.W v m n ∧ ∀ x, IU4102.rel Y v m x ↔ IU4102.rel Z v n x := by
  obtain ⟨A,G,K,R,_,_,_,diag⟩ := s.diagram
  obtain ⟨J,yj⟩ := IU4103.total diag.family ((diag.raw Y).mpr one.target)
  obtain ⟨J',zj⟩ := IU4103.total diag.family ((diag.raw Z).mpr two.target)
  have r : ReadDiagrams M.omega s.P.a s.L s.W s.T A G K R s.C s.E s.Q s.P.X s.B Y Z J J' :=
    ⟨diag.toFixedBank,s.P.hw,s.trees.height,s.trees.ladders,s.tower,yj,zj⟩
  let a : N M := ⟨m,(one.per.types km).2.2⟩
  let b : N M := ⟨n,(two.per.types ln).2.2⟩
  have dval := moved_value s one (k:=k) (l:=a) km
  have tval := moved_value s two (k:=l) (l:=b) ln
  have values := (rank_agreement s h act e.left e.right e.here e.below k l).mp match'
  have mn : SameNode s.E J J' v m n := (node_value s e.here yj zj a b).mpr
    (dval.symm.trans (values.trans tval))
  have simple : SimplePrefix s.E J v := fun i iv =>
    moved_simple s h act e.left one yj i (s.trees.height.1 _ e.here _ iv)
  obtain ⟨x,mx⟩ := one.target.cellAt e.here a.ok
  obtain ⟨y,ny⟩ := two.target.cellAt e.here b.ok
  have xy := r.reflectCell s.P.H e.here pre simple mn mx ny
  subst y
  refine ⟨?_,fun z => ⟨fun mz => (one.target.cellUnique mx mz) ▸ ny,
    fun nz => (two.target.cellUnique ny nz) ▸ mx⟩⟩
  by_cases suc : ∃ u, IU4102.succ u v
  · obtain ⟨u,pr⟩ := suc
    obtain ⟨f,yf,fx⟩ := mx
    obtain ⟨g,zg,gx⟩ := ny
    rcases ((r.successor s.P.H pr yf zg fx gx).mp mn).2.2 with ⟨no,no'⟩|⟨i,p,q,mp,nq,pq⟩
    · exact fun j t => iff_of_false (fun h' => no ⟨j,t,h'⟩) (fun h' => no' ⟨j,t,h'⟩)
    have eq := r.rigid s.P.H e.here pre simple (s.trees.parentType mp).1 pq
    exact s.trees.siblings s.P.H mp (eq.symm ▸ nq)
  have none {p i q : M.obj} (pp : PhysicalParent M.omega s.P.a s.L s.W v p i q) : False := by
    obtain ⟨_,_,_,_,_,_,_,_,_,vi,_⟩ := s.trees.parentType pp
    exact suc (tripleRankIsSucc s.P.H s.P.hw s.zero (s.allocation _ _ _ vi))
  exact fun _ _ => iff_of_false none none

#print axioms moved_simple
#print axioms prepared_below
#print axioms align
#print axioms moved_match
end IU4102PreparedSplit
