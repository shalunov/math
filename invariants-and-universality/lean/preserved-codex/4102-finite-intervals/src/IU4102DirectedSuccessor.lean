import IU4102RaisedMap
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


theorem raisedCoverage (H : ZF V)
    {w a L W C E Q P A G K M X B R I z o i j u b d f x y D s : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (da : le d a) (bd : succ b d) (n : PairNumbering w I z o)
    (dp : DirectedPlacement C E X B R u d b j f) (gx : RankedRoster w C d x)
    (r : UnionRoster w I z o x y) (yd : val f y D) (slots : RaisedSlots w C i f B j x s) :
    CoveredBy E B j s D := by
  intro J t k p dj jt kp
  obtain ⟨_,x',U,T,kx,xu,ut,tp⟩ := (slots.2 k p).mp kp
  exact (h.includedRead ut dj tp jt).mp ((dp.final x' y U D xu yd).mp (r.contains H ha lad tw da bd n gx kx))

theorem FixedDiagram.raiseTest (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O I z o i j u b d f x y U V' : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (sj : succ j i) (uj : le u j) (da : le d a) (bd : succ b d)
    (n : PairNumbering w I z o) (dp : DirectedPlacement C E X B R u d b j f)
    (gx : RankedRoster w C d x) (gy : RankedRoster w C d y) (ux : U ∈ X) (vx : V' ∈ X)
    (xu : RaiseAt w a L W C E B I z o i j f x U) (yv : RaiseAt w a L W C E B I z o i j f y V') :
    meet R u U V' ∧ (hit E d x y ↔ IncludedAt B E i U V') ∧ (hit E d x y → InclBefore B E i U V') := by
  obtain ⟨x',D,s,rx,xd,sx,ch⟩ := xu
  obtain ⟨y',D',t,ry,yd,ty,ch'⟩ := yv
  have cx := raisedCoverage H h.toFixedBank ha lad tw da bd n dp gx rx xd sx
  have cy := raisedCoverage H h.toFixedBank ha lad tw da bd n dp gy ry yd ty
  obtain ⟨early,back,fw⟩ := h.toFixedBank.changeTest H hw ha lad tw ia sj ux vx sx.1 ty.1 cx cy ch ch'
  have rev := (h.toFixedBank.changeTest H hw ha lad tw ia sj vx ux ty.1 sx.1 cy cx ch' ch).1
  have children := raisedSlotsInclusion H h.toFixedBank tw ia sj da bd dp gx gy sx ty
  have all' (p : hit E d x y) : InclBefore B E i D D' := by
    have lower := unionMonotone H tw da bd n gx gy rx ry p
    intro k ki
    rcases (sj k).mp ki with kj|rfl
    · exact dp.below x' y' D D' xd yd lower k kj
    · exact (dp.final x' y' D D' xd yd).mp lower
  refine ⟨?_,⟨fun p => fw (all' p) (children.mp p),fun p => children.mpr (back p)⟩,
    fun p k ki => (early k ki).mpr (all' p k ki)⟩
  intro k ku
  have ki := (sj k).mpr (.inl (subOfLe (ordMember (ordMember ha ia) (succMem sj)) uj k ku))
  have ka := ha.1 i ia k ki
  have e := (h.inclusionComparison ka (typed dp.map xd).2 (typed dp.map yd).2).mp
    (dp.early x' y' D D' xd yd k ku)
  exact (h.inclusionComparison ka ux vx).mpr ⟨(early k ki).mpr e.1,(rev k ki).mpr e.2⟩

/-- Raise a placed successor by one rank. All child evaluations are
taken in the original bank. Their union is placed once as a common
predecessor. The new physical row enumerates the child masks under
every available parent. -/
theorem FixedDiagram.directedSuccessor (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O I z o i j u b d e f : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (sj : succ j i) (uj : le u j) (ea : le e a) (bd : succ b d) (de : succ d e)
    (n : PairNumbering w I z o) (dp : DirectedPlacement C E X B R u d b j f) :
    ∃ g, DirectedPlacement C E X B R u e d i g := by
  have da : le d a := .inl (subOfLe ha ea d (succMem de))
  have ty (x : V) (cx : row C e x) := (successorDiagramRow H tw ea de x).mp cx
  have exists' (x : V) (cx : row C e x) :=
    h.toFixedBank.raiseExists H hw ha lad tw ia sj da bd n dp.map (ty x cx)
  obtain ⟨g,gg,eg⟩ := makeGraph (B := el X) H (rowSet tw.1 ea)
    (RaiseAt w a L W C E B I z o i j f)
    (ex (both (pairF 1 2 0) (raiseAtF 3 4 5 6 7 8 9 10 11 12 13 14 15 2 0)))
    (push w (push a (push L (push W (push C (push E (push B (push I
      (push z (push o (push i (push j fun _ => f))))))))))))
    (by intros; simp only [exS,andS,pairS,raiseAtS,push]) (by
      intro x U cx p
      obtain ⟨_,m,em⟩ := exists' x cx
      exact ((em U).mp p).symm ▸ m)
    (by
      intro x cx
      obtain ⟨U,_,em⟩ := exists' x cx
      exact ⟨U,em⟩)
  have read (x y U V' : V) (xu : val g x U) (yv : val g y V') :=
    h.raiseTest H hw ha lad tw ia sj uj da bd n dp (ty x (typed gg xu).1) (ty y (typed gg yv).1)
      (typed gg xu).2 (typed gg yv).2 ((eg x U).mp xu).2 ((eg y V').mp yv).2
  exact ⟨g,gg,fun x y U V' v l => (read x y U V' v l).1,
    fun x y U V' v l => (read x y U V' v l).2.1,fun x y U V' v l => (read x y U V' v l).2.2⟩

end IU4102.Native
