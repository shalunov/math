import RowNorm1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {s : ScalarSystem M} {o : Curve s} {c : AxisField s} {x y z W B F A d : M.obj}
variable {a b : MagnitudeCut s} {v u r : Vec s W}
variable {G : GroupCode M} {τ t : M.obj}

theorem row_midpoint (h : RowSet c o W B G.carrier d) (p : PowerAlgebra c.group G W)
    (q : PointScalars G c.S c.m τ W) (ht : M.mem t c.S)
    (e : joinVal M c.f t t = positiveCode (1 : MagnitudeCut s)) :
    MidpointLaw G d s.f o.P τ t := by
  intro x y hx hy
  have h₁ := product_mem G hx hy
  have h₂ := product_mem G hx (G.unary.2 _ hy).1
  obtain ⟨v,j,l⟩ := h.read hx
  obtain ⟨u,k,m⟩ := h.read hy
  obtain ⟨r,i,n⟩ := h.read (q.1.mem G ht h₁)
  obtain ⟨w,f,b'⟩ := h.read (q.1.mem G ht h₂)
  have law (a) (ha : M.mem a W) : (1+1)*(r.get a ha*r.get a ha+w.get a ha*w.get a ha) ≤
      v.get a ha*v.get a ha+u.get a ha*u.get a ha := by
    have xx := (j.map.2 _ ha).1
    have yy := (k.map.2 _ ha).1
    have r' : r.get a ha =
        c.mag (c.line.field.product.closed ht (c.line.field.addition.closed xx yy)) := by
      apply MagnitudeCut.unique
      change M.app r.raw a = _
      rw [i.raw _ ha,q.2 _ _ ht h₁ _ ha,p.mul _ _ hx hy _ ha]
      rfl
    have w' : w.get a ha = c.mag (c.line.field.product.closed ht
        (c.line.field.addition.closed xx (c.group.unary.2 _ yy).1)) := by
      apply MagnitudeCut.unique
      change M.app w.raw a = _
      rw [f.raw _ ha,q.2 _ _ ht h₂ _ ha,p.mul _ _ hx (G.unary.2 _ hy).1 _ ha,show M.app (M.app G.inv y) a = c.group.inverse (M.app y a) from p.inv _ hy _ ha]
      rfl
    rw [j.mag _ ha,k.mag _ ha,r',w',show _ = _ from c.bisection ht e xx yy]
    exact val_refl _
  have z := energy_clarkson n b' l.1 m.1 law
  rw [Lean.Grind.Semiring.right_distrib,MagnitudeCut.one_mul] at z
  exact z

structure InternalRows (c : AxisField s) (o : Curve s) (W B : M.obj) (G : GroupCode M)
    (τ d : M.obj) : Prop where
  rows : RowSet c o W B G.carrier d
  algebra : PowerAlgebra c.group G W
  scalars : PointScalars G c.S c.m τ W
  normed : RealNormed G s c.S c.A c.f c.m τ d

theorem internal_rows (c : AxisField s) (o : Curve s) (W B : M.obj) :
    ∃ G : GroupCode M, ∃ τ d, InternalRows c o W B G τ d := by
  obtain ⟨A,d,h⟩ := row_set c o W B
  obtain ⟨G,j,p⟩ := h.pointwise.group _
  subst A
  obtain ⟨τ,v⟩ := scalar_graph _ _ p c.action h.stable
  exact ⟨G,τ,d,h,p,v,row_real_norm h p v⟩

end IU1796.Lower
