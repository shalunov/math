import ScalarCopies1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g w τ σ θ W d j : M.obj} (G D E : GroupCode M)

theorem principal (q : Fractions M Q) (a : Radius M) :
    ∃ x, UpperCut M Q x ∧ ∀ r : Radius M, M.mem (frac r) x ↔ Strict a r := by
  obtain ⟨x,k,e⟩ := round_bounds q (L := M.singleton (frac a)) (by
    intro y hy
    have s := ((M.laws.pair_spec _ _ _).mp hy).elim id id
    exact s.symm ▸ q.has a) ⟨a,(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  refine ⟨x,k,fun r => (e r).trans ⟨?_,fun h =>
    ⟨a,h,(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩⟩⟩
  rintro ⟨c,l,t⟩
  have i := ((M.laws.pair_spec _ _ _).mp t).elim id id
  apply l.left
  apply below_iff.mp
  rw [i]
  exact below_iff.mpr (radius_self _)

structure ScalarLaws (Q R f g w σ : M.obj) : Prop where
  zero : ∀ x, M.mem x G.carrier → joinVal M σ Q x = G.id
  one : ∀ x, M.mem x G.carrier → joinVal M σ w x = x
  add : ∀ a b x, M.mem a R → M.mem b R → M.mem x G.carrier →
    joinVal M σ (joinVal M f a b) x = G.prod (joinVal M σ a x) (joinVal M σ b x)
  mul : ∀ a b x, M.mem a R → M.mem b R → M.mem x G.carrier →
    joinVal M σ (joinVal M g a b) x = joinVal M σ a (joinVal M σ b x)
  dist : ∀ a x y, M.mem a R → M.mem x G.carrier → M.mem y G.carrier →
    joinVal M σ a (G.prod x y) = G.prod (joinVal M σ a x) (joinVal M σ a y)

structure Coefficients (M : ZFCModel.{0}) (Q R f g w : M.obj) : Prop where
  line : CutLine M Q R
  add : RealOp M Q R f Radius.sum
  times : RealOp M Q R g Times
  one : M.mem w R
  test : ∀ r : Radius M, M.mem (frac r) w ↔ Strict (unitRadius M) r

theorem Coefficients.zero (c : Coefficients M Q R f g w) : M.mem Q R :=
  (c.line _).mpr (zero_cut c.add.1)

theorem PointScalars.laws (p : PowerAlgebra G D W) (v : PointScalars D R σ τ W)
    (c : Coefficients M Q R f g w) (h : ScalarLaws G Q R f g w σ) :
    ScalarLaws D Q R f g w τ := by
  have h' := fun {a x} (ha : M.mem a R) (hx : M.mem x D.carrier) => v.1.mem D ha hx
  have val {x Y} (hx : M.mem x D.carrier) (hy : M.mem Y W) := ((p.map _ hx).2 _ hy).1
  constructor
  · intro x hx
    apply map_unique (p.map _ (h' c.zero hx)) (p.map _ D.unit_mem)
    intro Y hy
    rw [v.2 _ _ c.zero hx _ hy,p.unit _ hy,h.zero _ (val hx hy)]
  · intro x hx
    apply map_unique (p.map _ (h' c.one hx)) (p.map _ hx)
    intro Y hy
    rw [v.2 _ _ c.one hx _ hy,h.one _ (val hx hy)]
  · intro a b x ha hb hx
    have d' := c.add.closed ha hb
    apply map_unique (p.map _ (h' d' hx)) (p.map _ (product_mem D (h' ha hx) (h' hb hx)))
    intro Y hy
    rw [v.2 _ _ d' hx _ hy,p.mul _ _ (h' ha hx) (h' hb hx) _ hy,
      v.2 _ _ ha hx _ hy,v.2 _ _ hb hx _ hy,h.add _ _ _ ha hb (val hx hy)]
  · intro a b x ha hb hx
    have d' := c.times.closed ha hb
    apply map_unique (p.map _ (h' d' hx)) (p.map _ (h' ha (h' hb hx)))
    intro Y hy
    rw [v.2 _ _ d' hx _ hy,v.2 _ _ ha (h' hb hx) _ hy,
      v.2 _ _ hb hx _ hy,h.mul _ _ _ ha hb (val hx hy)]
  · intro a x y ha hx hy
    have z := product_mem D hx hy
    apply map_unique (p.map _ (h' ha z)) (p.map _ (product_mem D (h' ha hx) (h' ha hy)))
    intro Y k
    rw [v.2 _ _ ha z _ k,p.mul _ _ (h' ha hx) (h' ha hy) _ k,p.mul _ _ hx hy _ k,
      v.2 _ _ ha hx _ k,v.2 _ _ ha hy _ k,h.dist _ _ _ ha (val hx k) (val hy k)]

end IU1796.History
