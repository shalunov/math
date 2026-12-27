import PointScalars1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D E : GroupCode M) {Q R g f b e τ j d a x y : M.obj}

theorem ScaleBound.congr (h : ScaleBound D R g τ b) (c : CutNorm D Q R f b)
    (v : NormDistance D b d) (s : Action D R τ) (u : ScalesDifference D R τ)
    (m : RealOp M Q R g Times) (ha : M.mem a R)
    (hx : M.mem x D.carrier) (hy : M.mem y D.carrier) (n : Near M d x y) :
    Near M d (joinVal M τ a x) (joinVal M τ a y) := by
  have k := v.near D c hx hy
  have l := delta_mem D hx hy
  have t := h _ _ ha l
  rw [k.mp n,m.zero_right c.line ha] at t
  apply (v.near D c (s.mem D ha hx) (s.mem D ha hy)).mpr
  rw [← u _ _ _ ha hx hy]
  exact M.laws.ext _ _ (fun _ => ⟨(c.cut D (s.mem D ha l)).sub _,t _⟩)

def PushAction (R τ θ j : M.obj) :=
  Action E R θ ∧ ∀ a x, M.mem a R → M.mem x D.carrier →
    joinVal M θ a (M.app j x) = M.app j (joinVal M τ a x)

theorem push_action (h : ScaleBound D R g τ b) (c : CutNorm D Q R f b)
    (v : NormDistance D b d) (s : Action D R τ) (u : ScalesDifference D R τ)
    (m : RealOp M Q R g Times) (r : Separation D E d j) :
    ∃ θ, PushAction D E R τ θ j := by
  obtain ⟨P,p,l⟩ := s
  obtain ⟨B,k⟩ := M.cartesian R E.carrier
  have sub : M.sub B P := by
    intro z hz
    obtain ⟨a,x,ha,hx,rfl⟩ := (k _).mp hz
    exact prod_hit p ha (r.reps.sub _ hx)
  obtain ⟨g',t,e⟩ := post l r.reps.map
  obtain ⟨θ,o,z⟩ := restrict_graph t sub (T := E.carrier) (fun _ i => (t.2 _ (sub _ i)).1)
  refine ⟨θ,⟨B,k,o⟩,?_⟩
  intro a x ha hx
  have jx := r.reps.val D hx
  have w := prod_hit k ha (r.reps.map.2 _ hx).1
  refine (z _ w).trans ((e _ (sub _ w)).trans ?_)
  symm
  exact (r.reps.equal _ _ (Action.mem D ⟨P,p,l⟩ ha hx) (Action.mem D ⟨P,p,l⟩ ha jx)).mpr
    (h.congr D c v ⟨P,p,l⟩ u m ha hx jx (r.reps.near _ hx))

theorem PushAction.bound {θ : M.obj} (t : PushAction D E R τ θ j) (s : Action D R τ)
    (h : ScaleBound D R g τ b) (r : Separation D E d j)
    (q : ∀ x, M.mem x D.carrier → M.app e (M.app j x) = M.app b x) :
    ScaleBound E R g θ e := by
  intro a x ha hx
  have y := r.reps.sub _ hx
  have l := t.2 _ _ ha y
  rw [r.reps.fixed _ hx] at l
  have u := q _ y
  rw [r.reps.fixed _ hx] at u
  rw [l,q _ (s.mem D ha y),u]
  exact h _ _ ha y

end IU1796.History
