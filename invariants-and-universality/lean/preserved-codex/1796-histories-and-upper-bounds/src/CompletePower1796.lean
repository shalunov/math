import RowApproximation1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G D E : GroupCode M) {Q R d b z U f P N j l t u e : M.obj}

/-- The full bounded internal omega-power, with limit length and its
    separated group. The same projection is used by all equations. -/
structure SequentialPower (Q R z d U l b t j e u : M.obj) : Prop where
  base : CutNorm G Q R z d
  balls : NormDistance G d b
  filter : FreeOmega M U
  alg : PowerAlgebra G D M.omega
  full : ∀ x, M.mem x D.carrier ↔ M.Map x M.omega G.carrier ∧ BoundedRow M U d x
  limit : LimitGraph M R M.omega U D.carrier d l
  quotient : Separation D E t j
  norm : CutNorm E Q R z e
  length : ∀ x, M.mem x D.carrier → M.app e (M.app j x) = M.app l x
  tests : NormDistance E e u

theorem SequentialPower.read (s : SequentialPower G D E Q R z d U l b t j e u)
    {x y : M.obj} (hx : M.mem x D.carrier) (hy : M.mem y D.carrier) (r : Radius M) :
    r.small u (M.app j x) (M.app j y) ↔
      ∃ a, Strict a r ∧ Large M U (fun i => a.small b (M.app x i) (M.app y i)) := by
  have q := s.quotient
  have v : difference E (M.app j x) (M.app j y) = M.app j (difference D x y) := by
    unfold difference
    rw [q.hom.2.2 _ _ (inverse_mem D hx) hy,q.inv _ hx]
  have m := delta_mem D hx hy
  rw [s.tests _ _ (q.reps.map.2 _ hx).1 (q.reps.map.2 _ hy).1,v,s.length _ m,
    s.limit.read D s.filter.ultra m]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  have k (i) (hi : M.mem i M.omega) :
      M.mem (frac a) (M.app d (M.app (difference D x y) i)) ↔
      a.small b (M.app x i) (M.app y i) := by
    rw [s.alg.delta G D hx hy hi,s.balls _ _ ((s.alg.map _ hx).2 _ hi).1 ((s.alg.map _ hy).2 _ hi).1]
  constructor
  · rintro ⟨B,h,p⟩
    exact ⟨B,h,fun _ w => (k _ (s.filter.ultra.sub h _ w)).mp (p _ w)⟩
  · rintro ⟨B,h,p⟩
    exact ⟨B,h,fun _ w => (k _ (s.filter.ultra.sub h _ w)).mpr (p _ w)⟩

theorem SequentialPower.proximity (s : SequentialPower G D E Q R z d U l b t j e u) :
    ReadsProximity E U b u := by
  intro x y hx hy r h
  have v := s.quotient.reps
  have i := v.sub _ hx
  have k := v.sub _ hy
  have a := s.read G D E i k r
  rw [v.fixed _ hx,v.fixed _ hy] at a
  obtain ⟨c,d',B,hb,p⟩ := a.mp h
  refine ⟨B,hb,?_⟩
  intro Y hY
  have m := s.filter.ultra.sub hb _ hY
  have w := ((s.alg.map _ i).2 _ m).1
  have l' := ((s.alg.map _ k).2 _ m).1
  exact (s.balls _ _ w l' r).mpr ((s.base.cut G (delta_mem G w l')).upper _ _ d'.1
    ((s.balls _ _ w l' c).mp (p Y hY)))

theorem SequentialPower.complete (s : SequentialPower G D E Q R z d U l b t j e u)
    (ab : Abelian E) : CutComplete E e := by
  refine ⟨u,s.tests,?_⟩
  intro f m h
  have q := s.base.add.1
  obtain ⟨P,p,onto⟩ := enumerate_radii q
  obtain ⟨N,c,v⟩ := tail_control q p m h
  have a := s.quotient.reps
  have rows := fun x (hx : M.mem x E.carrier) => s.alg.map _ (a.sub _ hx)
  obtain ⟨y,my',k⟩ := row_approximation G E q p m c v s.filter rows (s.proximity G D E)
  have hy := (s.full _).mpr ⟨my',row_bound G E q p m c s.filter.ultra s.base s.balls rows
    (fun _ i => ((s.full _).mp (a.sub _ i)).2) my' k⟩
  have pre := s.tests.pre E s.norm ab
  refine ⟨_,(a.map.2 _ hy).1,?_⟩
  intro r
  obtain ⟨b',t',w,g⟩ := two_steps r
  obtain ⟨i,d'⟩ := smaller_radius b'
  obtain ⟨n,hn,np⟩ := onto _ (q.has i)
  have hn' := (c.2 _ hn).1
  have h' := M.laws.infinity.1.2 _ hn'
  have hj := (m.2 _ h').1
  have near : b'.small u (M.app f (M.succ (M.app N n))) (M.app j y) := by
    have e' := s.read G D E (a.sub _ hj) hy b'
    rw [a.fixed _ hj] at e'
    apply e'.mpr
    obtain ⟨B,g',o⟩ := k _ hn
    refine ⟨i,d',B,g',?_⟩
    intro Y ht
    have l' := o Y ht
    rw [np] at l'
    exact test_iff.mp l'
  refine ⟨_,hn',?_⟩
  intro x hx lx
  have z' := (m.2 _ hx).1
  have ay := (a.map.2 _ hy).1
  have sm := v _ hn _ _ hx h' lx ((M.mem_succ _ _).mpr (.inr rfl))
  rw [np] at sm
  exact pre.upper _ _ z' ay _ _ g
    (pre.triangle _ _ _ z' hj ay _ _ _ w
      (pre.upper _ _ z' hj _ _ d'.1 (test_iff.mp sm)) near)

end IU1796.History
