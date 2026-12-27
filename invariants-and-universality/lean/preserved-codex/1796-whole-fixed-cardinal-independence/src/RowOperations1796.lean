import InternalLength1796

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

theorem sum_capture (p : Captures c x v) (q : Captures c y u) (m : M.Map z W c.S)
    (e : ∀ i, M.mem i W → M.app z i = c.group.prod (M.app x i) (M.app y i)) :
    ∃ r : Vec s W, Captures c z r := by
  obtain ⟨I,h,t⟩ := v.fin
  obtain ⟨J,k,l⟩ := u.fin
  apply captures_of_finite m (finite_union h k)
  intro i hi n
  have a' := (p.zero hi).mp ((v.get_eq hi).mpr (t _ hi (fun g => n
    ((pair_union _ _ _ _).mpr (.inl g)))))
  have b' := (q.zero hi).mp ((u.get_eq hi).mpr (l _ hi (fun g => n
    ((pair_union _ _ _ _).mpr (.inr g)))))
  rw [e _ hi,a',b']
  exact (c.group.unit_law _ c.group.unit_mem).1

theorem sum_bound (p : Captures c x v) (q : Captures c y u) (j : Captures c z r)
    (e : ∀ i, M.mem i W → M.app z i = c.group.prod (M.app x i) (M.app y i)) :
    ∀ i hi, r.get i hi ≤ v.get i hi + u.get i hi := by
  intro i hi
  rw [p.mag _ hi,q.mag _ hi]
  have eq : r.get i hi =
      c.mag (c.line.field.addition.closed (p.map.2 _ hi).1 (q.map.2 _ hi).1) :=
    MagnitudeCut.unique ((j.raw i hi).trans (congrArg (M.app c.A) (e _ hi)))
  rw [eq]
  exact c.mag_add _ _

theorem RowSet.pointwise (h : RowSet c o W B A d) : Pointwise c.group W A := by
  obtain ⟨H,g,full⟩ := product_functions c.group W
  refine ⟨fun _ hx => h.map hx,⟨_,(h.1 _).mpr ⟨_,read_zero o B
    (g.map _ H.unit_mem) g.unit⟩,g.unit⟩,?_,?_⟩
  · intro x hx
    obtain ⟨v,p,l⟩ := h.read hx
    have b' := full x p.map
    exact ⟨_,(h.1 _).mpr ⟨_,v,read_inv p (g.map _ (H.unary.2 _ b').1) (g.inv _ b'),l⟩,
      g.inv _ b'⟩
  intro x y hx hy
  obtain ⟨v,p,l⟩ := h.read hx
  obtain ⟨u,q,k⟩ := h.read hy
  have i := full x p.map
  have j := full y q.map
  obtain ⟨r,t⟩ := sum_capture p q (g.map _ (product_mem H i j)) (g.mul _ _ i j)
  obtain ⟨a,f⟩ := (l.triangle k (sum_bound p q t (g.mul _ _ i j))).length
  exact ⟨_,(h.1 _).mpr ⟨a,r,t,f⟩,g.mul _ _ i j⟩

theorem scale_capture {t} (ht : M.mem t c.S) (p : Captures c x v) (m : M.Map y W c.S)
    (e : ∀ i, M.mem i W → M.app y i = joinVal M c.m t (M.app x i))
    (l : Length o B v a) : ReadsLength c o W B y (c.mag ht*a) := by
  obtain ⟨r,k⟩ := v.stretch (c.mag ht)
  refine ⟨r,Captures.intro m ?_,l.scale _ k⟩
  intro i hi
  rw [e _ hi]
  have j := k i hi
  rw [p.mag _ hi,← c.mag_mul ht (p.map.2 _ hi).1] at j
  exact congrArg MagnitudeCut.obj j

theorem RowSet.stable (h : RowSet c o W B A d) : StableScalars M c.S c.m W A := by
  intro t x ht hx
  obtain ⟨v,p,l⟩ := h.read hx
  obtain ⟨P,r,m⟩ := c.action
  obtain ⟨I,f⟩ := M.relate W P (push x (M.env t))
    (fun w => ∃ b, M.atPair (w 2) (w 0) b ∧ w 1 = M.ordered (w 3) b) (by sets16410)
  change M.Rel W P I (fun i y => ∃ b, M.atPair x i b ∧ y = M.ordered t b) at f
  obtain ⟨Y,u,k⟩ := ZFCModel.select f (fun _ hi => ⟨_,prod_hit r ht (p.map.2 _ hi).1,
    _,(p.map.2 _ hi).2,rfl⟩)
  obtain ⟨y,g,w⟩ := precompose u m
  have e (i) (hi : M.mem i W) : M.app y i = joinVal M c.m t (M.app x i) := by
    obtain ⟨b,q,j⟩ := k _ hi
    rw [w _ hi,j,map_at p.map q]
    rfl
  exact ⟨_,(h.1 _).mpr ⟨_,scale_capture ht p g e l⟩,e⟩

end IU1796.Lower
