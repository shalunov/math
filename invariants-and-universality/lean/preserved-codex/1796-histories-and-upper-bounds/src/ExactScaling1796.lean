import UniformProduct1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R d σ τ θ f g b e W U a x y j w : M.obj} (G D E : GroupCode M)

def Homogeneous (R g τ b : M.obj) :=
  ∀ a x, M.mem a R → M.mem x D.carrier →
    M.app b (joinVal M τ a x) = joinVal M g a (M.app b x)

theorem limit_scale (p : PowerAlgebra G D W) (s : PointScalars D R σ τ W)
    (u : MaxFIP M W U) (v : LimitGraph M R W U D.carrier d b)
    (h : LengthRules G Q R d σ f g) (c : CutNorm D Q R f b) (m : ScalarLaws D Q R f g w τ) :
    Homogeneous D R g τ b := by
  intro a x ha hx
  have q := h.add.1
  have l := s.1.mem D ha hx
  by_cases pos : a = Q
  · subst a
    have cut := c.cut D hx
    apply M.laws.ext
    intro z
    rw [m.zero _ hx,c.zero]
    refine ⟨?_,((h.line _).mp (h.times.closed ha (c.norm.2 _ hx).1)).sub _⟩
    intro hz
    obtain ⟨r,rfl⟩ := (q _).mp hz
    obtain ⟨t,k⟩ := cut.finite
    obtain ⟨i,j,o,n⟩ := small_factor t r
    exact (h.times.2.2 _ _ ha (c.norm.2 _ hx).1 r).mpr ⟨i,t,j,q.has i,k,o.swap,n⟩
  refine M.laws.ext _ _ (fun z => ⟨?_,scale_bound G D p s u v h _ _ ha hx z⟩)
  intro hz
  obtain ⟨r,rfl⟩ := (q _).mp ((c.cut D l).sub _ hz)
  obtain ⟨t,w',B,vb,k⟩ := (v.read D u l r).mp hz
  have ac := (h.line _).mp ha
  obtain ⟨i,z,l',j,y,lo,hi,div,lt,mul,n⟩ := scalar_window q ac pos w'
  refine (h.times.2.2 _ _ ha (v.1.2 _ hx).1 r).mpr ⟨z,j,y,hi,?_,mul,n⟩
  refine (v.read D u hx j).mpr ⟨l',lt,B,vb,?_⟩
  intro Y hy
  have m' := u.sub vb _ hy
  have o := ((p.map _ hx).2 _ m').1
  have l0 := k _ hy
  dsimp only at l0
  rw [s.2 _ _ ha hx _ m',h.homogeneous _ _ ha o] at l0
  obtain ⟨α,β,γ,a',b',e',d'⟩ := (h.times.2.2 _ _ ha (h.norm.2 _ o).1 t).mp l0
  have low := (radius_le_total i α).resolve_right (fun d => lo (ac.upper _ _ d a'))
  obtain ⟨δ,z'⟩ := times_exists i β
  have le := le_radius (z'.monotone e' low (radius_self _)) d'.1
  exact ((h.line _).mp (h.norm.2 _ o).1).upper β l' (z'.divide div le) b'

theorem PushAction.scale {t : M.obj} (v : PushAction D E R τ θ j) (s : Action D R τ)
    (h : Homogeneous D R g τ b) (r : Separation D E t j)
    (q : ∀ x, M.mem x D.carrier → M.app e (M.app j x) = M.app b x) :
    Homogeneous E R g θ e := by
  intro a x ha hx
  obtain ⟨y,hy,rfl⟩ := r.onto D E _ hx
  rw [v.2 _ _ ha hy,q _ (s.mem D ha hy),q _ hy,h _ _ ha hy]

end IU1796.History
