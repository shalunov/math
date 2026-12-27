import IU4102OccurrenceRun
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Descent of a reduction through two quotient presentations in the
model. Neither quotient needs a section. -/
theorem descendExact (H : ZF V) {A B C D : V → Prop} {p q f : V}
    (bi : internal B) (gp : graph p A B) (op : onto p B)
    (gq : graph q C D) (gf : graph f A C)
    (matchK : ∀ x y s t, val f x s → val f y t → (kernel p x y ↔ kernel q s t)) :
    ∃ g, graph g B D ∧ inj g ∧ ∀ i j, val g i j ↔ ∃ x s, val p x i ∧ val f x s ∧ val q s j := by
  obtain ⟨m,gm,em⟩ := chain H gf gq
  obtain ⟨g,gg,eg⟩ := descend H bi gp op gm (by
    rintro x y ⟨i,xi,yi⟩
    obtain ⟨s,xs⟩ := total gf (typed gp xi).1
    obtain ⟨t,yt⟩ := total gf (typed gp yi).1
    obtain ⟨j,sj,tj⟩ := (matchK x y s t xs yt).mp ⟨i,xi,yi⟩
    exact ⟨j,(em x j).mpr ⟨s,xs,sj⟩,(em y j).mpr ⟨t,yt,tj⟩⟩)
  have atG (i j : V) : val g i j ↔ ∃ x s, val p x i ∧ val f x s ∧ val q s j := by
    refine (eg i j).trans ⟨?_,?_⟩
    · rintro ⟨x,xi,xj⟩
      obtain ⟨s,xs,sj⟩ := (em x j).mp xj
      exact ⟨x,s,xi,xs,sj⟩
    · rintro ⟨x,s,xi,xs,sj⟩
      exact ⟨x,xi,(em x j).mpr ⟨s,xs,sj⟩⟩
  refine ⟨g,gg,?_,atG⟩
  intro i k j ij kj
  obtain ⟨x,s,xi,xs,sj⟩ := (atG i j).mp ij
  obtain ⟨y,t,yk,yt,tj⟩ := (atG k j).mp kj
  exact (kerEq gp xi yk).mp ((matchK x y s t xs yt).mpr ⟨j,sj,tj⟩)

/-- In particular, a surjection exact on the two restricted prefix
relations induces an actual bijection of their class sets. -/
theorem quotientOfSurjection (H : ZF V) {X Y R P v f : V}
    (rx : EquivOnSet X (meet R v)) (py : EquivOnSet Y (meet P v))
    (gf : maps f X Y) (of' : onto f (el Y))
    (pull : ∀ x y s t, val f x s → val f y t → (meet R v x y ↔ meet P v s t)) :
    ∃ b, ModelBijection (cls (el X) (meet R v)) (cls (el Y) (meet P v)) b ∧
      ∀ A D, val b A D → ∀ y, y ∈ D ↔ ∃ x, x ∈ A ∧ val f x y := by
  obtain ⟨p,gp,op,kp,ep⟩ := classGraph H rx.1 rx.2.1 rx.2.2
  obtain ⟨q,gq,oq,kq,eq⟩ := classGraph H py.1 py.2.1 py.2.2
  obtain ⟨b,gb,ib,eb⟩ := descendExact H (internalClassSet H rx) gp op gq gf (by
    intro x y s t xs yt
    exact (kp x y (typed gf xs).1 (typed gf yt).1).trans ((pull x y s t xs yt).trans
      (kq s t (typed gf xs).2 (typed gf yt).2).symm))
  refine ⟨b,⟨gb,ib,?_⟩,?_⟩
  · intro D cd
    obtain ⟨s,sd⟩ := oq D cd
    obtain ⟨x,xs⟩ := of' s (typed gq sd).1
    obtain ⟨A,xa⟩ := total gp (typed gf xs).1
    exact ⟨A,(eb A D).mpr ⟨x,s,xa,xs,sd⟩⟩
  · intro A D ad y
    obtain ⟨x,s,xa,xs,sd⟩ := (eb A D).mp ad
    refine (eq s D sd y).trans ⟨?_,?_⟩
    · rintro ⟨hy,r⟩
      obtain ⟨z,zy⟩ := of' y hy
      exact ⟨z,(ep x A xa z).mpr ⟨(typed gf zy).1,(pull x z s y xs zy).mpr r⟩,zy⟩
    · rintro ⟨z,za,zy⟩
      exact ⟨(typed gf zy).2,(pull x z s y xs zy).mp ((ep x A xa z).mp za).2⟩

theorem FixedDiagram.cut {w a L C E Q W P A G K M X B F' R Y q O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    {u x y : V} (ua : sub u a) (hx : x ∈ X) (hy : y ∈ X) :
    meet R u x y ↔ ∀ i, i ∈ u → EvaluatedMatch B E i x y :=
  ⟨fun r i iu => ((h.atRank i x y (ua i iu)).mp (r i iu)).2.2,
   fun r i iu => (h.atRank i x y (ua i iu)).mpr ⟨hx,hy,r i iu⟩⟩

theorem FixedDiagram.equivalence {w a L C E Q W P A G K M X B F' R Y q O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    {u D : V} (ua : sub u a) (dx : sub D X) : EquivOnSet D (meet R u) := by
  have cut (x y : V) (hx : x ∈ D) (hy : y ∈ D) : meet R u x y ↔ TopAgreement F' u x y :=
    (h.cut ua (dx x hx) (dx y hy)).trans (forall_congr' fun i =>
      imp_congr_right fun iu => (h.comparison i x y (ua i iu)).symm)
  exact ⟨fun x hx => (cut x x hx hx).mpr fun i iu => labelRefl h.labels (ua i iu) (dx x hx),
    fun x y hx hy r => (cut y x hy hx).mpr fun i iu => labelSymm ((cut x y hx hy).mp r i iu),
    fun x y z hx hy hz r s => (cut x z hx hz).mpr fun i iu =>
      labelTrans h.labels ((cut x y hx hy).mp r i iu) ((cut y z hy hz).mp s i iu)⟩

theorem FixedDiagram.prefixBound (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O v D : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (va : le v a) (pv : ¬ void v) (dx : sub D X) :
    emb (cls (el D) (meet R v)) (row Q v) := by
  obtain ⟨f,gf,ef⟩ := h.upper v va
  obtain ⟨g,gg,eg⟩ := restrictGraph (C := el D) (D := row C v) H gf
    ⟨D,fun _ => Iff.rfl⟩ dx (fun _ _ _ t => (typed gf t).2)
  obtain ⟨t,gt,_,kt,_⟩ := quotientMap H tw lad ha va pv
  have eq := h.equivalence (subOfLe ha va) dx
  obtain ⟨p,gp,op,kp,_⟩ := classGraph H eq.1 eq.2.1 eq.2.2
  obtain ⟨s,gs,is',_⟩ := descendExact H (internalClassSet H eq) gp op gt gg (by
    intro x y k l xk yl
    have ⟨xd,xk'⟩ := (eg x k).mp xk
    have ⟨yd,yl'⟩ := (eg y l).mp yl
    exact (kp x y xd yd).trans ((h.cut (subOfLe ha va) (dx x xd) (dx y yd)).trans
      ((ef x y k l xk' yl').symm.trans (kt k l (typed gg xk).2 (typed gg yl).2).symm)))
  exact ⟨s,gs,is'⟩

end IU4102.Native
