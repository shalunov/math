import RowCoordinates1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {T U P W B n q r b D i : M.obj} {s : ScalarSystem M} {o : Curve s} {c : AxisField s}

variable {v : Vec s W} {x a d : MagnitudeCut s} {N J : M.obj}

theorem thin_bound (o : Curve s) (h : Thin B v) : Bound o B v (moment o v) :=
  fun _ _ p => p v h

theorem marked_bound (h : Counts s N J) (hn : M.mem n M.omega)
    (m : M.Map q n W) (inj : M.InjOn q n) (vals : UniformRow v q n a)
    (thin : Thin B v) (len : Length o B v d)
    (gap : ¬ o.atCut x ≤ h.get hn * o.atCut a) : d ≤ x := by
  obtain ⟨u,f,g⟩ := moment_read o v
  have p : UniformRow u q n (o.atCut a) := by
    intro i hi
    rw [g _ hi]
    exact ⟨fun t => by rw [(vals _ hi).1 t],fun t => by rw [(vals _ hi).2 t,o.zero]⟩
  have k := len.2 _ (thin_bound o thin)
  rw [← f,uniform_sum h hn m inj p] at k
  exact (val_compare _ _).resolve_right fun e => gap (val_trans (o.mono e) k)

theorem unmarked_bound (h : Counts s N J) (hn : M.mem n M.omega)
    (m : M.Map q n W) (inj : M.InjOn q n) (vals : UniformRow v q n a)
    (fin : FiniteSet M D) (hd : M.mem D B) (sub : ∀ i, M.mem i D ↔ Passed M n q i)
    (len : Length o B v d) (scale : h.get hn*(a*a) = 1+1) : 1 ≤ d := by
  obtain ⟨w,t,y⟩ := indicator_price (W := W) (B := B) o fin (fun _ k => k D hd)
  obtain ⟨u,f,g⟩ := score_read v w
  have p : UniformRow u q n (a*a) := by
    intro i hi
    rw [g _ hi]
    constructor
    · intro z
      rw [(y _ hi).1 ((sub _).mpr z),(vals _ hi).1 z,MagnitudeCut.one_mul]
    intro z
    rw [(vals _ hi).2 z,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero]
  have j := len.1 _ _ t
  rw [← f,uniform_sum h hn m inj p,scale] at j
  exact o.exponent.reflects_order (1 : MagnitudeCut s).valid d.valid
    (show o.atCut 1 ≤ o.atCut d by rw [o.one]; exact val_cancel_add _ j)

theorem row_axes {G : GroupCode M} {τ l}
    (h : InternalRows c o W B G τ l) (sw : M.AtMost W M.K) (size : M.AtMost G.carrier M.K)
    (a : MagnitudeCut s) : ∃ F, BasisGroup c.group G W (positiveCode a) F := by
  obtain ⟨H,F,p⟩ := basis_group c.group (c.pos a) sw
  refine ⟨F,h.algebra,size,⟨p.axes.1,?_⟩,p.diag,p.off⟩
  intro i hi
  obtain ⟨v,t⟩ := captures_of_finite (c := c) (p.map _ (p.axes.2 _ hi).1) (single_finite M i)
    (fun j hj ne => p.off _ _ hi hj (fun f => ne ((singleton_read _ _ _).mpr f)))
  have thin : Thin B v := by
    intro D _ j k hj hk _ _ nj nk
    have fix {z} (hz : M.mem z W) (nz : v.get z hz ≠ 0) : z = i :=
      byContradiction fun e => nz ((t.zero hz).mpr (p.off _ _ hi hz e))
    exact (fix hj nj).trans (fix hk nk).symm
  obtain ⟨b,len⟩ := (thin_bound o thin).length
  exact ⟨(h.rows.1 _).mpr ⟨b,v,t,len⟩,(p.axes.2 _ hi).2⟩

end IU1796.Lower
