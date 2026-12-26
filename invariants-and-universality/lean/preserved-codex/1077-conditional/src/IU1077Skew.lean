import IU1077Chain
import IU1077Koopman

set_option autoImplicit false
open scoped Classical ENNReal
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter
variable {G D K : Type} [Group G] [Group D] [Group K]
  [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]

theorem left_right_count (a b : K) :
    MeasurePreserving (fun k => a * k * b⁻¹) count count := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton ?_⟩
  intro k
  rw [map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : (fun u => a * u * b⁻¹) ⁻¹' ({k} : Set K) = {a⁻¹ * (k * b)} := by
    ext u
    change a * u * b⁻¹ = k ↔ u = a⁻¹ * (k * b)
    rw [mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq]
  rw [he,count_singleton,count_singleton]

abbrev skewMeasure (G K : Type) [MeasurableSpace K] := (pairs G).prod (count : Measure K)

def twist (c : Cocycle G K) (A B : Set (Shots G)) (g : G) (q : Pair G × K) :
    Pair G × K :=
  (simultaneous g q.1, c.c g (mix A q.1) * q.2 * (c.c g (mix B q.1))⁻¹)

set_option maxHeartbeats 1000000 in
theorem twist_preserves (c : Cocycle G K) {A B : Set (Shots G)}
    (ma : MeasurableSet A) (mb : MeasurableSet B) (g : G) :
    MeasurePreserving (twist c A B g) (skewMeasure G K) (skewMeasure G K) := by
  have mc : Measurable (c.c g) := measurable_to_countable' (c.measurable g)
  have m : Measurable (twist c A B g) :=
    ((simultaneous_preserves g).measurable.comp measurable_fst).prodMk
      ((((mc.comp (mix_preserves ma).measurable).comp measurable_fst).mul measurable_snd).mul
        ((mc.comp (mix_preserves mb).measurable).comp measurable_fst).inv)
  refine ⟨m,?_⟩
  apply Measure.ext
  intro S ms
  rw [map_apply m ms,Measure.prod_apply (m ms),Measure.prod_apply ms]
  refine Eq.trans (b := ∫⁻ p : Pair G, (count : Measure K) (Prod.mk (simultaneous g p) ⁻¹' S) ∂pairs G) ?_ ((simultaneous_preserves g).lintegral_comp
    (measurable_measure_prodMk_left (ν := count) ms))
  apply lintegral_congr
  intro p
  exact (left_right_count (c.c g (mix A p)) (c.c g (mix B p))).measure_preimage
    (measurable_prodMk_left (x := simultaneous g p) ms).nullMeasurableSet

def skew (i : D →* G) (c : Cocycle G K) {A B : Set (Shots G)}
    (ma : MeasurableSet A) (mb : MeasurableSet B) : Dynamics D (skewMeasure G K) where
  act d := twist c A B (i d)
  mp d := twist_preserves c ma mb (i d)
  one := by
    intro q
    have hc (x : Shots G) : c.c 1 x = 1 := by
      have h := c.law 1 1 x
      rw [one_mul,shift_one] at h
      exact mul_left_cancel (h.symm.trans (mul_one _).symm)
    simp [twist,map_one,simultaneous,Prod.map,hc]
  mul := by
    intro d e q
    have hs (g h : G) (p : Pair G) :
        simultaneous (g*h) p = simultaneous g (simultaneous h p) :=
      Prod.ext (shift_mul _ _ _) (shift_mul _ _ _)
    simp only [twist,map_mul,hs,c.law,mix_shift,mul_inv_rev,mul_assoc]

end
end IU1077
