import RowOperations1796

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

theorem row_norm (h : RowSet c o W B G.carrier d) (p : PowerAlgebra c.group G W) :
    CutNorm G s.Q s.R s.f d ∧ Definite G s.Q d := by
  refine ⟨⟨s.coeff.line,s.coeff.add,h.2.1,h.2.2 _ _ (read_zero o B
      (h.map G.unit_mem) p.unit),?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨v,k,l⟩ := h.read hx
    exact h.2.2 _ _ ⟨v,read_inv k (h.map (G.unary.2 _ hx).1) (p.inv x hx),l⟩
  · intro x y hx hy
    obtain ⟨v,k,l⟩ := h.read hx
    obtain ⟨u,j,m⟩ := h.read hy
    obtain ⟨r,q,t⟩ := h.read (product_mem G hx hy)
    exact t.le (l.triangle m (sum_bound k j q (p.mul x y hx hy)))
  intro x hx e
  obtain ⟨v,k,l⟩ := h.read hx
  exact map_unique k.map (h.map G.unit_mem) (fun _ hi =>
    ((k.zero hi).mp (l.zero (MagnitudeCut.unique e) _ hi)).trans (p.unit _ hi).symm)

theorem signed_laws (p : PowerAlgebra c.group G W) (v : PointScalars G c.S c.m τ W) :
    ScalarLaws G (positiveCode (0 : MagnitudeCut s)) c.S c.f c.m (positiveCode (1 : MagnitudeCut s)) τ := by
  have act := fun {a x} (ha : M.mem a c.S) (hx : M.mem x G.carrier) => v.1.mem G ha hx
  have ev {x i} (hx : M.mem x G.carrier) (hi : M.mem i W) := ((p.map _ hx).2 _ hi).1
  have base := c.line.field
  have laws := c.laws
  constructor
  · intro x hx
    apply map_unique (p.map _ (act base.zero hx)) (p.map _ G.unit_mem)
    intro i hi
    rw [v.2 _ _ base.zero hx _ hi,p.unit _ hi,laws.zero _ (ev hx hi)]
  · intro x hx
    apply map_unique (p.map _ (act base.one hx)) (p.map _ hx)
    intro i hi
    rw [v.2 _ _ base.one hx _ hi,laws.one _ (ev hx hi)]
  · intro a b x ha hb hx
    have u := base.addition.closed ha hb
    apply map_unique (p.map _ (act u hx)) (p.map _ (product_mem G (act ha hx) (act hb hx)))
    intro i hi
    rw [v.2 _ _ u hx _ hi,p.mul _ _ (act ha hx) (act hb hx) _ hi,
      v.2 _ _ ha hx _ hi,v.2 _ _ hb hx _ hi,laws.add _ _ _ ha hb (ev hx hi)]
  · intro a b x ha hb hx
    have u := base.product.closed ha hb
    apply map_unique (p.map _ (act u hx)) (p.map _ (act ha (act hb hx)))
    intro i hi
    rw [v.2 _ _ u hx _ hi,v.2 _ _ ha (act hb hx) _ hi,v.2 _ _ hb hx _ hi,
      laws.mul _ _ _ ha hb (ev hx hi)]
  intro a x y ha hx hy
  have z := product_mem G hx hy
  apply map_unique (p.map _ (act ha z)) (p.map _ (product_mem G (act ha hx) (act ha hy)))
  intro i hi
  rw [v.2 _ _ ha z _ hi,p.mul _ _ (act ha hx) (act ha hy) _ hi,p.mul _ _ hx hy _ hi,
    v.2 _ _ ha hx _ hi,v.2 _ _ ha hy _ hi,laws.dist _ _ _ ha (ev hx hi) (ev hy hi)]

theorem row_real_norm (h : RowSet c o W B G.carrier d) (p : PowerAlgebra c.group G W)
    (v : PointScalars G c.S c.m τ W) : RealNormed G s c.S c.A c.f c.m τ d := by
  obtain ⟨n,j⟩ := row_norm h p
  refine ⟨p.abelian _ _ c.abelian,n,j,v.1,signed_laws p v,?_⟩
  intro a x ha hx
  obtain ⟨r,u,l⟩ := h.read hx
  exact h.2.2 _ _ (scale_capture ha u (h.map (v.1.mem G ha hx)) (v.2 _ _ ha hx) l)

end IU1796.Lower
