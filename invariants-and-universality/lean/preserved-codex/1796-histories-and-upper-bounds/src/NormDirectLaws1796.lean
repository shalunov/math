import NormDirectAction1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D : GroupCode M) {Q R f g w P a Z τ x y : M.obj}

theorem Records.same_values (r : Records M Q R f g w P a Z) (s : Restricted D M.K Z)
    (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (v : ∀ (J : GroupCode M) ρ d, M.mem (recordAt J ρ d) Z → NormSpace J Q R f g w ρ d →
      M.app x (recordAt J ρ d) = M.app y (recordAt J ρ d)) : x = y := by
  apply r.ext s.sections hx hy
  intro J i h
  obtain ⟨ρ,d,rfl,_,n,_⟩ := r.parts J h
  exact v J ρ d h n

theorem direct_laws (c : Coefficients M Q R f g w) (r : Records M Q R f g w P a Z)
    (s : Restricted D M.K Z) (l : ScalesRecords D R Z τ) : ScalarLaws D Q R f g w τ := by
  have ev {x} (hx : M.mem x D.carrier) {J : GroupCode M} {ρ d} (h : M.mem (recordAt J ρ d) Z) : M.mem (M.app x (recordAt J ρ d)) J.carrier :=
    ((s.sections _).mp hx).2.1 J (M.ordered ρ d) h
  have scale {u x} (hu : M.mem u R) (hx : M.mem x D.carrier) := l.1.mem D hu hx
  have both (p : M.obj → M.obj → M.obj) {i j m n : M.obj} (v : i = j) (z : m = n) : p i m = p j n := by rw [v,z]
  constructor
  · intro x hx
    apply r.same_values D s (scale c.zero hx) D.unit_mem
    intro J ρ d h n
    rw [l.2 _ _ c.zero hx _ _ _ h,n.laws.zero _ (ev hx h)]
    exact (s.neutral J _ h).symm
  · intro x hx
    apply r.same_values D s (scale c.one hx) hx
    intro J ρ d h n
    rw [l.2 _ _ c.one hx _ _ _ h,n.laws.one _ (ev hx h)]
  · intro u v x hu hv hx
    have m := c.add.closed hu hv
    apply r.same_values D s (scale m hx) (product_mem D (scale hu hx) (scale hv hx))
    intro J ρ d h n
    unfold recordAt at *
    rw [s.product _ _ (scale hu hx) (scale hv hx) _ _ h]
    exact (l.2 _ _ m hx _ _ _ h).trans ((n.laws.add _ _ _ hu hv (ev hx h)).trans
      (both J.prod (l.2 _ _ hu hx _ _ _ h).symm (l.2 _ _ hv hx _ _ _ h).symm))
  · intro u v x hu hv hx
    have m := c.times.closed hu hv
    apply r.same_values D s (scale m hx) (scale hu (scale hv hx))
    intro J ρ d h n
    rw [l.2 _ _ m hx _ _ _ h,l.2 _ _ hu (scale hv hx) _ _ _ h,l.2 _ _ hv hx _ _ _ h,
      n.laws.mul _ _ _ hu hv (ev hx h)]
  · intro u x y hu hx hy
    apply r.same_values D s (scale hu (product_mem D hx hy)) (product_mem D (scale hu hx) (scale hu hy))
    intro J ρ d h n
    rw [l.2 _ _ hu (product_mem D hx hy) _ _ _ h]
    unfold recordAt at *
    rw [s.product _ _ hx hy _ _ h,s.product _ _ (scale hu hx) (scale hu hy) _ _ h]
    exact (n.laws.dist _ _ _ hu (ev hx h) (ev hy h)).trans
      (both J.prod (l.2 _ _ hu hx _ _ _ h).symm (l.2 _ _ hu hy _ _ _ h).symm)

end IU1796.History
