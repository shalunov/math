import QuotientLength1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G D : GroupCode M) {Q R d σ τ f g b W U a x y : M.obj}

def PointScalars (R σ τ W : M.obj) := Action D R τ ∧
  ∀ a x, M.mem a R → M.mem x D.carrier → ∀ Y, M.mem Y W →
    M.app (joinVal M τ a x) Y = joinVal M σ a (M.app x Y)

theorem scalar_graph (p : PowerAlgebra G D W) (s : Action G R σ)
    (t : StableScalars M R σ W D.carrier) : ∃ τ, PointScalars D R σ τ W := by
  obtain ⟨P,k⟩ := M.cartesian R D.carrier
  obtain ⟨A,r,u⟩ := s
  obtain ⟨T,l⟩ := M.relate P D.carrier (M.env σ)
    (fun v => ∃ a x, v 0 = M.ordered a x ∧ ∀ Y i j, M.atPair x Y i →
      M.atPair (v 1) Y j → Mult M (v 2) a i j) (by unfold Mult; sets16410)
  change M.Rel P D.carrier T (fun c y => ∃ a x, c = M.ordered a x ∧
    ∀ Y i j, M.atPair x Y i → M.atPair y Y j → Mult M σ a i j) at l
  obtain ⟨τ,m,e⟩ := ZFCModel.select l (fun c hc => by
    obtain ⟨a,x,ha,hx,rfl⟩ := (k _).mp hc
    obtain ⟨z,hz,j⟩ := t _ _ ha hx
    refine ⟨z,hz,a,x,rfl,?_⟩
    intro Y i b hi hb
    have w := (pair_domain (p.map _ hx) hi).1
    rw [← map_at (p.map _ hx) hi,← map_at (p.map _ hz) hb,j _ w]
    exact ⟨_,rfl,(u.2 _ (prod_hit r ha ((p.map _ hx).2 _ w).1)).2⟩)
  refine ⟨τ,⟨P,k,m⟩,?_⟩
  intro a x ha hx Y hy
  have s' := prod_hit k ha hx
  obtain ⟨i,b,w,n⟩ := e _ s'
  obtain ⟨rfl,rfl⟩ := ordered_inj w
  obtain ⟨_,rfl,h⟩ := n _ _ _ ((p.map _ hx).2 _ hy).2 ((p.map _ (m.2 _ s').1).2 _ hy).2
  exact (map_at u h).symm

def ScalesDifference (R σ : M.obj) :=
  ∀ a x y, M.mem a R → M.mem x G.carrier → M.mem y G.carrier →
    joinVal M σ a (difference G x y) = difference G (joinVal M σ a x) (joinVal M σ a y)

theorem PowerAlgebra.delta (p : PowerAlgebra G D W) (hx : M.mem x D.carrier)
    (hy : M.mem y D.carrier) {i : M.obj} (hi : M.mem i W) :
    M.app (difference D x y) i = difference G (M.app x i) (M.app y i) := by
  unfold difference
  rw [p.mul _ _ (inverse_mem D hx) hy _ hi,p.inv _ hx _ hi]

theorem PointScalars.diff (p : PowerAlgebra G D W) (t : PointScalars D R σ τ W)
    (h : ScalesDifference G R σ) : ScalesDifference D R τ := by
  intro a x y ha hx hy
  have j := t.1.mem D ha hx
  have k := t.1.mem D ha hy
  apply map_unique (p.map _ (t.1.mem D ha (delta_mem D hx hy))) (p.map _ (delta_mem D j k))
  intro Y w
  rw [t.2 _ _ ha (delta_mem D hx hy) _ w,p.delta G D hx hy w,p.delta G D j k w,
    t.2 _ _ ha hx _ w,t.2 _ _ ha hy _ w]
  exact h _ _ _ ha ((p.map _ hx).2 _ w).1 ((p.map _ hy).2 _ w).1

def ScaleBound (R g τ b : M.obj) :=
  ∀ a x, M.mem a R → M.mem x D.carrier →
    M.sub (joinVal M g a (M.app b x)) (M.app b (joinVal M τ a x))

theorem scale_bound (p : PowerAlgebra G D W) (s : PointScalars D R σ τ W)
    (u : MaxFIP M W U) (v : LimitGraph M R W U D.carrier d b)
    (h : LengthRules G Q R d σ f g) : ScaleBound D R g τ b := by
  intro a x ha hx z hz
  have k := (v.1.2 _ hx).1
  obtain ⟨r,rfl⟩ := (h.times.1 _).mp (((h.line _).mp (h.times.closed ha k)).sub _ hz)
  obtain ⟨i,j,c,hi,hj,l,w⟩ := (h.times.2.2 _ _ ha k r).mp hz
  obtain ⟨B,t,e⟩ := v.high D u h.line hx hj
  refine (v.read D u (s.1.mem D ha hx) r).mpr ⟨c,w,B,t,?_⟩
  intro Y hy
  have m := u.sub t _ hy
  have o := ((p.map _ hx).2 _ m).1
  rw [s.2 _ _ ha hx _ m,h.homogeneous _ _ ha o]
  obtain ⟨a',a1,a2⟩ := ((h.line _).mp ha).round _ hi
  obtain ⟨b',b1,b2⟩ := ((h.line _).mp (h.norm.2 _ o).1).round _ (e _ hy)
  obtain ⟨c',d'⟩ := times_exists a' b'
  exact (h.times.2.2 _ _ ha (h.norm.2 _ o).1 c).mpr ⟨a',b',c',a2,b2,d',a1.mul b1 d' l⟩

end IU1796.History
