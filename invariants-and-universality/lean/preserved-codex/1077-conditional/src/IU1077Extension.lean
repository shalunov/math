import IU1077Discrete

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function MeasureTheory Set Filter

variable {G D K : Type} [Group G] [Group D] [Group K]

def UntwistsOn (i : D →* G) (c : Cocycle G K) (ρ : D →* K) (t : (G → Bool) → K) : Prop :=
  (∀ k, MeasurableSet {x | t x = k}) ∧
    ∀ d, ∀ᵐ x ∂fair G, c.c (i d) x = t (shift (i d) x) * ρ d * (t x)⁻¹

/-- Change of coordinates, retaining the everywhere cocycle law. -/
def adjusted [Countable K] (c : Cocycle G K) (t : (G → Bool) → K)
    (mt : ∀ k, MeasurableSet {x | t x = k}) : Cocycle G K where
  c g x := (t (shift g x))⁻¹ * c.c g x * t x
  measurable g k := by
    let : MeasurableSpace K := ⊤
    let : MeasurableSingletonClass K := ⟨fun _ => trivial⟩
    have m : Measurable t := measurable_to_countable' mt
    have mc : Measurable (c.c g) := measurable_to_countable' (c.measurable g)
    have mf : Measurable (fun v : K × K × K => v.1⁻¹ * v.2.1 * v.2.2) :=
      measurable_of_countable _
    exact (mf.comp ((m.comp (shift_measurable g)).prodMk (mc.prodMk m))) (measurableSet_singleton k)
  law g h x := by
    rw [c.law,shift_mul]
    simp only [mul_assoc,mul_inv_cancel_left]

/-- Extension from the infinite normal group, with actual measurable
cohomology and no change to the transfer function. -/
theorem extend_untwisting [Infinite D] [Countable K]
    (i : D →* G) (hi : Injective i)
    (hn : ∀ g : G, ∃ α : D →* D, ∀ d, g * i d = i (α d) * g)
    (c : Cocycle G K) (ρ : D →* K) (t : (G → Bool) → K)
    (h : UntwistsOn i c ρ t) :
    ∃ π : G →* K, π.comp i = ρ ∧ Untwists c π t := by
  let b := adjusted c t h.1
  have hd (d : D) : ∀ᵐ x ∂fair G, b.c (i d) x = ρ d := by
    filter_upwards [h.2 d] with x hx
    change (t (shift (i d) x))⁻¹ * c.c (i d) x * t x = _
    rw [hx,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right]
  have fixed (g : G) : ∃ k, ∀ᵐ x ∂fair G, b.c g x = k := by
    obtain ⟨α,hα⟩ := hn g
    apply countable_factor i hi (ρ.comp α) ρ _ (b.measurable g)
    intro d
    filter_upwards [hd d,(shift_preserving g).quasiMeasurePreserving.ae (hd (α d))] with x hx hy
    apply eq_mul_inv_iff_mul_eq.mpr
    rw [← hx,← b.law,hα,b.law,hy,MonoidHom.comp_apply]
  choose p hp using fixed
  have mul (g h : G) : p (g*h) = p g * p h := by
    obtain ⟨x,hx,hy,hz⟩ := ((hp (g*h)).and
      (((shift_preserving h).quasiMeasurePreserving.ae (hp g)).and (hp h))).exists
    exact hx.symm.trans ((b.law g h x).trans (congrArg₂ (· * ·) hy hz))
  let π : G →* K := {
    toFun := p
    map_mul' := mul
    map_one' := by exact (mul_left_cancel
      (show p 1 * p 1 = p 1 * 1 from by rw [← mul,one_mul,mul_one])) }
  refine ⟨π,?_,h.1,?_⟩
  · ext d
    obtain ⟨_,hx,hy⟩ := ((hp (i d)).and (hd d)).exists
    exact hx.symm.trans hy
  intro g
  filter_upwards [hp g] with x hx
  change c.c g x = t (shift g x) * p g * (t x)⁻¹
  rw [← hx]
  change c.c g x = t (shift g x) * ((t (shift g x))⁻¹ * c.c g x * t x) * (t x)⁻¹
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right]

end
end IU1077
