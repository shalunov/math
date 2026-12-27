import ClarksonBoundary1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G D E : GroupCode M) {Q R T U p f P V d b e σ τ θ j t a W : M.obj}

theorem quotient_midpoints (k : Separation D E t j) (v : PushAction D E R τ θ j)
    (s : Action D R τ) (ha : M.mem a R)
    (z : ∀ x, M.mem x D.carrier → M.app e (M.app j x) = M.app b x)
    (h : MidpointLaw D b f P τ a) : MidpointLaw E e f P θ a := by
  intro x y hx hy
  obtain ⟨r,hr,rfl⟩ := k.onto D E _ hx
  obtain ⟨l,hl,rfl⟩ := k.onto D E _ hy
  have u := inverse_mem D hl
  have i := product_mem D hr hl
  have n := product_mem D hr u
  unfold MidpointTest
  rw [z _ hr,z _ hl,← k.inv _ hl,← k.hom.2.2 _ _ hr u,← k.hom.2.2 _ _ hr hl,
    v.2 _ _ ha i,v.2 _ _ ha n,z _ (s.mem D ha i),z _ (s.mem D ha n)]
  exact h _ _ hr hl

theorem power_midpoints (o : Exponent M Q R T U p f P) (h : MidpointLaw G d f P σ a)
    (ha : M.mem a R)
    (q : PowerAlgebra G D W) (s : PointScalars D R σ τ W)
    (u : MaxFIP M W V) (v : LimitGraph M R W V D.carrier d b) :
    MidpointLaw D b f P τ a ∨ BoundaryFailure M R f P W V := by
  by_cases l : MidpointLaw D b f P τ a
  · exact .inl l
  right
  apply Classical.byContradiction
  intro no
  apply l
  intro x y hx hy
  apply Classical.byContradiction
  intro bad
  have i := product_mem D hx hy
  have n := product_mem D hx (inverse_mem D hy)
  have z := s.1.mem D ha i
  have w := s.1.mem D ha n
  obtain ⟨L,l1,c1,a1⟩ := v.2 _ hx
  obtain ⟨H,l2,c2,a2⟩ := v.2 _ hy
  obtain ⟨Z,l3,c3,a3⟩ := v.2 _ z
  obtain ⟨B,l4,c4,a4⟩ := v.2 _ w
  refine no (o.failure u l1 l2 l3 l4 (v.1.2 _ hx).1 (v.1.2 _ hy).1 (v.1.2 _ z).1
    (v.1.2 _ w).1 a1 a2 a3 a4 ?_ bad)
  intro Y k
  rw [c1 _ k,c2 _ k,c3 _ k,c4 _ k,s.2 _ _ ha i _ k,s.2 _ _ ha n _ k,
    q.mul _ _ hx hy _ k,q.mul _ _ hx (inverse_mem D hy) _ k,q.inv _ hy _ k]
  exact h _ _ ((q.map _ hx).2 _ k).1 ((q.map _ hy).2 _ k).1

theorem power_quotient_midpoints (o : Exponent M Q R T U p f P) (h : MidpointLaw G d f P σ a)
    (ha : M.mem a R)
    (q : PowerAlgebra G D W) (s : PointScalars D R σ τ W)
    (u : MaxFIP M W V) (v : LimitGraph M R W V D.carrier d b)
    (k : Separation D E t j) (w : PushAction D E R τ θ j)
    (z : ∀ x, M.mem x D.carrier → M.app e (M.app j x) = M.app b x) :
    MidpointLaw E e f P θ a ∨ BoundaryFailure M R f P W V :=
  (power_midpoints G D o h ha q s u v).imp_left (quotient_midpoints D E k w s.1 ha z)

end IU1796.History
