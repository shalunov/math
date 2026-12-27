import ScalarLaws1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g w τ θ b j : M.obj} (D E : GroupCode M)

theorem ScalarLaws.respects (s : Action D R τ) (h : ScalarLaws D Q R f g w τ) :
    ScalesDifference D R τ := by
  intro a x y ha hx hy
  have z := s.mem D ha D.unit_mem
  have ix := inverse_mem D hx
  have jx := s.mem D ha hx
  have k := s.mem D ha ix
  have id : joinVal M τ a D.id = D.id := by
    have v := h.dist _ _ _ ha D.unit_mem D.unit_mem
    rw [(show D.prod D.id D.id = D.id from (D.unit_law _ D.unit_mem).1)] at v
    have u := congrArg (D.prod (D.inverse (joinVal M τ a D.id))) v
    rw [← assoc D (inverse_mem D z) z z,
      (show D.prod (D.inverse (joinVal M τ a D.id)) (joinVal M τ a D.id) = D.id from
        (D.inv_law _ z).1)] at u
    exact (show D.prod D.id (joinVal M τ a D.id) = joinVal M τ a D.id from
      (D.unit_law _ z).1).symm.trans u.symm
  have l := h.dist _ _ _ ha ix hx
  rw [(show D.prod (D.inverse x) x = D.id from (D.inv_law _ hx).1),id] at l
  have t := congrArg (fun u => D.prod u (D.inverse (joinVal M τ a x))) l
  rw [assoc D k jx (inverse_mem D jx),
    (show D.prod (joinVal M τ a x) (D.inverse (joinVal M τ a x)) = D.id from (D.inv_law _ jx).2),
    (show D.prod (joinVal M τ a (D.inverse x)) D.id = joinVal M τ a (D.inverse x) from
      (D.unit_law _ k).2),
    (show D.prod D.id (D.inverse (joinVal M τ a x)) = D.inverse (joinVal M τ a x) from
      (D.unit_law _ (inverse_mem D jx)).1)] at t
  unfold difference
  rw [h.dist _ _ _ ha ix hy,← t]

theorem PushAction.laws (t : PushAction D E R τ θ j) (s : Action D R τ)
    (r : Separation D E b j) (c : Coefficients M Q R f g w)
    (h : ScalarLaws D Q R f g w τ) : ScalarLaws E Q R f g w θ := by
  constructor
  · intro x hx0
    obtain ⟨x,hx,rfl⟩ := r.onto D E x hx0
    rw [t.2 _ _ c.zero hx,h.zero _ hx,r.hom.2.1]
  · intro x hx0
    obtain ⟨x,hx,rfl⟩ := r.onto D E x hx0
    rw [t.2 _ _ c.one hx,h.one _ hx]
  · intro a b x ha hb hx0
    obtain ⟨x,hx,rfl⟩ := r.onto D E x hx0
    rw [t.2 _ _ (c.add.closed ha hb) hx,t.2 _ _ ha hx,t.2 _ _ hb hx,
      h.add _ _ _ ha hb hx,r.hom.2.2 _ _ (s.mem D ha hx) (s.mem D hb hx)]
  · intro a b x ha hb hx0
    obtain ⟨x,hx,rfl⟩ := r.onto D E x hx0
    rw [t.2 _ _ (c.times.closed ha hb) hx,t.2 _ _ hb hx,t.2 _ _ ha (s.mem D hb hx),
      h.mul _ _ _ ha hb hx]
  · intro a x y ha hx0 hy0
    obtain ⟨x,hx,rfl⟩ := r.onto D E x hx0
    obtain ⟨y,hy,rfl⟩ := r.onto D E y hy0
    rw [← r.hom.2.2 _ _ hx hy,t.2 _ _ ha (product_mem D hx hy),t.2 _ _ ha hx,
      t.2 _ _ ha hy,h.dist _ _ _ ha hx hy,r.hom.2.2 _ _ (s.mem D ha hx) (s.mem D ha hy)]

end IU1796.History
