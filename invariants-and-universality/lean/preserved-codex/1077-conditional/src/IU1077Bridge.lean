import IU1077Rectangle

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter

variable {G D K : Type} [Group G] [Group D] [Group K] [Infinite D] [Countable K]

/-- The two-sample criterion for untwisting on D. -/
theorem bridge_on (i : D →* G) (hi : Injective i)
    (c : Cocycle G K) (φ : Pair G → K) (h : Bridge i c φ) :
    ∃ (ρ : D →* K) (t : Shots G → K), UntwistsOn i c ρ t := by
  obtain ⟨t,s,mt,hs⟩ := factor_bridge i hi c φ h
  let b := adjusted c t mt
  have fixed (d : D) : ∃ k, ∀ᵐ x ∂fair G, b.c (i d) x = k := by
    have he := (h.2 d).and (hs.and ((simultaneous_preserves (i d)).quasiMeasurePreserving.ae hs))
    have sw : MeasurePreserving Prod.swap (pairs G) (pairs G) := measurePreserving_swap
    obtain ⟨z,hz⟩ := (ae_ae_of_ae_prod (sw.quasiMeasurePreserving.ae he)).exists
    refine ⟨s (shift (i d) z) * c.c (i d) z * (s z)⁻¹,?_⟩
    filter_upwards [hz] with x hx
    obtain ⟨hx,ha,hb⟩ := hx
    rw [hb,ha] at hx
    change t (shift (i d) x) * s (shift (i d) z) =
      c.c (i d) x * (t x * s z) * (c.c (i d) z)⁻¹ at hx
    change (t (shift (i d) x))⁻¹ * c.c (i d) x * t x = _
    rw [mul_assoc,inv_mul_eq_iff_eq_mul,← mul_assoc,← mul_assoc,hx,
      inv_mul_cancel_right,← mul_assoc,mul_inv_cancel_right]
  choose p hp using fixed
  have mul (a d : D) : p (a*d) = p a * p d := by
    obtain ⟨x,hx,hy,hz⟩ := ((hp (a*d)).and
      (((shift_preserving (i d)).quasiMeasurePreserving.ae (hp a)).and (hp d))).exists
    rw [map_mul,b.law,hy,hz] at hx
    exact hx.symm
  let ρ : D →* K := {
    toFun := p
    map_mul' := mul
    map_one' := mul_left_cancel (show p 1 * p 1 = p 1 * 1 from by rw [← mul,one_mul,mul_one]) }
  refine ⟨ρ,t,mt,?_⟩
  intro d
  filter_upwards [hp d] with x hx
  change c.c (i d) x = t (shift (i d) x) * p d * (t x)⁻¹
  rw [← hx]
  change c.c (i d) x = t (shift (i d) x) *
    ((t (shift (i d) x))⁻¹ * c.c (i d) x * t x) * (t x)⁻¹
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right]

theorem bridge_untwists (i : D →* G) (hi : Injective i)
    (hn : ∀ g : G, ∃ α : D →* D, ∀ d, g * i d = i (α d) * g)
    (c : Cocycle G K) (φ : Pair G → K) (h : Bridge i c φ) :
    ∃ (π : G →* K) (t : Shots G → K), Untwists c π t := by
  obtain ⟨ρ,t,ht⟩ := bridge_on i hi c φ h
  obtain ⟨π,_,hπ⟩ := extend_untwisting i hi hn c ρ t ht
  exact ⟨π,t,hπ⟩

theorem normal_left (D G : Type) [Group D] [Group G] (g : D × G) :
    ∃ α : D →* D, ∀ d, g * MonoidHom.inl D G d = MonoidHom.inl D G (α d) * g := by
  refine ⟨(MulAut.conj g.1).toMonoidHom,fun d => ?_⟩
  apply Prod.ext <;> simp

theorem normal_right (G D : Type) [Group G] [Group D] (g : G × D) :
    ∃ α : D →* D, ∀ d, g * MonoidHom.inr G D d = MonoidHom.inr G D (α d) * g := by
  refine ⟨(MulAut.conj g.2).toMonoidHom,fun d => ?_⟩
  apply Prod.ext <;> simp

end
end IU1077
