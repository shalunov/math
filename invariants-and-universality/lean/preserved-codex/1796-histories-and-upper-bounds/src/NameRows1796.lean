import QuotientGauge1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {A B x W U N r f a h d V Z F : M.obj}

theorem index_row (size : M.AtMost A M.K) (m : M.Map h A X) (e : M.mem x X) :
    ∃ j r, M.Map j A M.K ∧ M.Map r M.K X ∧ ∀ u, M.mem u A → M.app r (M.app j u) = M.app h u := by
  obtain ⟨j,mj,i⟩ := size
  obtain ⟨R,s⟩ := M.relate M.K X (push j (M.env h))
    (fun v => ∀ u, M.atPair (v 2) u (v 0) → M.atPair (v 3) u (v 1)) (by sets16410)
  change M.Rel M.K X R (fun b z => ∀ u, M.atPair j u b → M.atPair h u z) at s
  obtain ⟨r,mr,t⟩ := ZFCModel.select s (fun b _ => by
    by_cases yes : ∃ u, M.atPair j u b
    · obtain ⟨u,p⟩ := yes
      have hu := (pair_domain mj p).1
      refine ⟨_,(m.2 _ hu).1,?_⟩
      intro v w
      have k := i _ _ (pair_domain mj w).1 hu ((map_at mj w).trans (map_at mj p).symm)
      subst v
      exact (m.2 _ hu).2
    · exact ⟨_,e,fun _ b => (yes ⟨_,b⟩).elim⟩)
  exact ⟨j,r,mj,mr,fun _ p => (map_at m (t _ (mj.2 _ p).1 _ (mj.2 _ p).2)).symm⟩

variable (G D : GroupCode M)

theorem axis_map (p : PowerAlgebra G D W) (w : Witness M G.carrier V F N W U)
    (a : Axes M W N D.carrier) :
    ∃ l, M.Map l N D.carrier ∧ ∀ z, M.mem z N → ∀ Y, M.mem Y W →
      M.app (M.app l z) Y = M.app Y z := by
  obtain ⟨R,s⟩ := M.relate N D.carrier (M.env W)
    (fun v => ∀ Y b, M.atPair (v 1) Y b → M.atPair Y (v 0) b) (by sets16410)
  change M.Rel N D.carrier R (fun z u => ∀ Y b, M.atPair u Y b → M.atPair Y z b) at s
  obtain ⟨l,m,e⟩ := ZFCModel.select s (fun z hz => by
    obtain ⟨u,hu,g⟩ := a _ hz
    refine ⟨u,hu,?_⟩
    intro Y b k
    have hy := (pair_domain (p.map _ hu) k).1
    rw [← map_at (p.map _ hu) k,g _ hy]
    exact (((w.space _).mp hy).2 _ hz).2)
  exact ⟨l,m,fun _ hz _ hy => (map_at ((w.space _).mp hy)
    (e _ hz _ _ ((p.map _ (m.2 _ hz).1).2 _ hy).2)).symm⟩

structure RowLift (A h d l : M.obj) : Prop where
  map : M.Map l A D.carrier
  unit : ∀ x, M.mem x A → M.app h x = G.id → Large M U (fun Y =>
    M.app (M.app l x) Y = M.app D.id Y)
  product : ∀ x y z, M.mem x A → M.mem y A → M.mem z A →
    G.prod (M.app h x) (M.app h y) = M.app h z →
    Large M U (fun Y => M.app (D.prod (M.app l x) (M.app l y)) Y = M.app (M.app l z) Y)
  test : ∀ x y, M.mem x A → M.mem y A → ∀ q : Radius M,
    q.small d (M.app h x) (M.app h y) ↔
      Large M U (fun Y => q.small d (M.app (M.app l x) Y) (M.app (M.app l y) Y))

theorem row_lift (g : GroupWitness G d V Z F N W U) (p : PowerAlgebra G D W)
    (a : Axes M W N D.carrier) (size : M.AtMost A M.K) (m : M.Map h A G.carrier) :
    ∃ l, RowLift G D (U := U) A h d l := by
  obtain ⟨j,r,mj,mr,key⟩ := index_row size m G.unit_mem
  obtain ⟨f,n⟩ := g.histories.labels.name mr
  have tr := g.row G mr n
  obtain ⟨s,ms,b⟩ := axis_map G D p g.witness a
  obtain ⟨u,mu,q⟩ := post mj n.1
  obtain ⟨l,ml,t⟩ := post mu ms
  have eq (x) (hx : M.mem x A) (Y) (hy : M.mem Y W) :
      M.app (M.app l x) Y = M.app Y (M.app f (M.app j x)) := by
    rw [t _ hx,b _ (mu.2 _ hx).1 _ hy,q _ hx]
  have v := g.witness.ultra
  refine ⟨l,ml,?_,?_,?_⟩
  · intro x hx e
    obtain ⟨C,c,d'⟩ := (tr.unit _ (mj.2 _ hx).1).mp ((key _ hx).trans e)
    refine ⟨C,c,fun Y b' => ?_⟩
    dsimp only
    rw [eq _ hx _ (v.sub c _ b'),p.unit _ (v.sub c _ b')]
    exact d' _ b'
  · intro x y z hx hy hz e
    have a' := tr.mul _ _ _ (mj.2 _ hx).1 (mj.2 _ hy).1 (mj.2 _ hz).1
    rw [key _ hx,key _ hy,key _ hz] at a'
    obtain ⟨C,c,d'⟩ := a'.mp e
    refine ⟨C,c,fun Y b' => ?_⟩
    have w := v.sub c _ b'
    dsimp only
    rw [p.mul _ _ (ml.2 _ hx).1 (ml.2 _ hy).1 _ w,eq _ hx _ w,eq _ hy _ w,eq _ hz _ w]
    exact d' _ b'
  · intro x y hx hy k
    have a' := tr.ball _ _ (mj.2 _ hx).1 (mj.2 _ hy).1 k
    rw [key _ hx,key _ hy] at a'
    apply a'.trans
    constructor
    · rintro ⟨C,c,d'⟩
      refine ⟨C,c,fun Y b' => ?_⟩
      dsimp only
      rw [eq _ hx _ (v.sub c _ b'),eq _ hy _ (v.sub c _ b')]
      exact d' _ b'
    · rintro ⟨C,c,d'⟩
      refine ⟨C,c,fun Y b' => ?_⟩
      dsimp only
      rw [← eq _ hx _ (v.sub c _ b'),← eq _ hy _ (v.sub c _ b')]
      exact d' _ b'

end IU1796.History
