import LengthGraph1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M}

structure AxisField (s : ScalarSystem M) where
  S : M.obj
  A : M.obj
  f : M.obj
  m : M.obj
  L : M.obj
  line : RealLine s S f m L
  abs : Magnitude M S s.R A

namespace AxisField
variable (c : AxisField s) {x y : M.obj}

theorem neg_graph : ∃ i, M.Map i c.S c.S ∧ ∀ z, M.mem z c.S →
    joinVal M c.f z (M.app i z) = positiveCode (0 : MagnitudeCut s) := by
  let O := positiveCode (0 : MagnitudeCut s)
  obtain ⟨P,t⟩ := M.relate c.S c.S (push c.f (M.env O))
    (fun v => Ground.Mult M (v 2) (v 0) (v 1) (v 3)) (by unfold Ground.Mult; sets16410)
  change M.Rel c.S c.S P (fun x y => Ground.Mult M c.f x y O) at t
  obtain ⟨_,k,b⟩ := c.line.add.1
  obtain ⟨i,m,j⟩ := ZFCModel.select t (fun z hz => by
    obtain ⟨y,hy,e⟩ := c.line.field.negate _ hz
    change M.app c.f (M.ordered z y) = O at e
    exact ⟨y,hy,_,rfl,e ▸ (b.2 _ (prod_hit k hz hy)).2⟩)
  refine ⟨i,m,fun z hz => ?_⟩
  obtain ⟨_,rfl,h⟩ := j _ hz
  exact map_at b h

noncomputable def group : GroupCode M := by
  let i := Classical.choose c.neg_graph
  have r := Classical.choose_spec c.neg_graph
  have h := c.line.field
  exact ⟨c.S,c.f,positiveCode (0 : MagnitudeCut s),i,h.zero,h.addition,r.1,h.addAssoc,
    fun x hx => ⟨(h.addComm _ _ h.zero hx).trans (h.addZero _ hx),h.addZero _ hx⟩,
    fun x hx => ⟨(h.addComm _ _ (r.1.2 _ hx).1 hx).trans (r.2 _ hx),r.2 _ hx⟩⟩

theorem abelian : Abelian c.group := c.line.field.addComm

theorem action : Action c.group c.S c.m := c.line.mul.1

theorem laws : ScalarLaws c.group (positiveCode (0 : MagnitudeCut s)) c.S c.f c.m
    (positiveCode (1 : MagnitudeCut s)) c.m := by
  have h := c.line.field
  refine ⟨?_,fun x hx => (h.mulComm _ _ h.one hx).trans (h.mulOne _ hx),?_,h.mulAssoc,h.distrib⟩
  · intro x hx
    obtain ⟨a,b,r⟩ := parts_of s c.line.signed hx
    exact (c.line.mul.2 _ _ _ _ _ _ (positive_rep 0) r.rep).equal (positive_rep 0) (by grind)
  intro a b x ha hb hx
  exact (h.mulComm _ _ (h.addition.closed ha hb) hx).trans ((h.distrib _ _ _ hx ha hb).trans
    (congrArg₂ (joinVal M c.f) (h.mulComm _ _ hx ha) (h.mulComm _ _ hx hb)))

end AxisField

end IU1796.Lower
