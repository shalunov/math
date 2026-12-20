module

public import SKR102FixedGenericPartitionPrefix

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK

/-- The multiplicative factor for the linear oscillator coupling, as used
by the physical slab Hamiltonian at the cut β·b. -/
def r102SlabCouplingFactor (b ε : ℝ) (i : Fin 2) : ℝ :=
  1+ε*(if i=0 then 1-b else -b)

/-- Stationary comparison mark after eliminating the phonon. The original
unmodulated complementary bath B is retained in both static partitions. -/
def r102SlabStaticMark {β : ℝ} (hb : 0<β) (B : Kern) (a w b ε : ℝ) (i : Fin 2) : Kern :=
  B+(a*(r102SlabCouplingFactor b ε i)^2) • probeMark hb w

theorem r102_slab_static_mark_eq_offset {β : ℝ} (hb : 0<β)
    (B : Kern) (a w b ε : ℝ) (i : Fin 2) :
    r102SlabStaticMark hb B a w b ε i=
      B+a • probeMark hb w+
        r102StaticOscModOffset a (r102IntervalSlabValues 0 b i) ε • probeMark hb w := by
  unfold r102SlabStaticMark r102SlabCouplingFactor r102StaticOscModOffset r102IntervalSlabValues
  rw [add_assoc,←add_smul]
  congr 2
  split <;> ring

theorem r102_slab_clock_normalization {β b : ℝ} (hb : 0<β) (h : b∈Icc (0:ℝ) 1) :
    β*b∈Icc (0:ℝ) β ∧ (β*b)/β=b ∧ (β-β*b)/β=1-b := by
  refine ⟨⟨mul_nonneg hb.le h.1,?_⟩,?_,?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left h.2 hb.le
  · field_simp
  · field_simp

theorem r102_slab_coupling_positive {b ε : ℝ}
    (h : b∈Icc (0:ℝ) 1) (hε : |ε|<1) (i : Fin 2) :
    0<r102SlabCouplingFactor b ε i := by
  have hx : |(if i=0 then 1-b else -b)|≤1 := by
    split
    · rw [abs_of_nonneg (by linarith [h.2])]
      linarith [h.1]
    · rw [abs_neg,abs_of_nonneg h.1]
      exact h.2
  have hy : |ε*(if i=0 then 1-b else -b)|<1 :=
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg ε) hx : _≤|ε|).trans_lt hε
  unfold r102SlabCouplingFactor
  linarith [(abs_lt.mp hy).1]

/-- The two zero-length boundary cases are native algebra, not
trace-class claims at zero physical slab duration. -/
theorem r102_slab_endpoint_modulated_mark {β : ℝ} (hb : 0<β)
    (a w ε b : ℝ) (h : b=0 ∨ b=1) :
    r102OscModMark hb a w ε (r102IntervalModulation 0 b)
      (r102_interval_modulation_tame 0 b)=a • probeMark hb w := by
  let f := r102IntervalModulation 0 b
  let tf := r102_interval_modulation_tame 0 b
  have z (t : ℝ) (ht : t∈Ioc (0:ℝ) 1) : f t=0 := by
    rcases h with h | h
    · simp [f,r102IntervalModulation,h]
    · simp [f,r102IntervalModulation,h,ht]
  have ac : ∀ᵐ v ∂clock2,v.1∈Ioc (0:ℝ) 1 ∧ v.2∈Ioc (0:ℝ) 1 := by
    unfold clock2 clock
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have L : r102OscModLinear hb a w f tf=0 := by
    apply Lp.ext
    filter_upwards [ac, r102_original_modulated_probe_linear_ae hb a w f tf,
      Lp.coeFn_zero (α:=ℝ×ℝ) (E:=ℝ) (p:=2) (μ:=clock2)] with v hv hL h0
    rw [hL,h0,z _ hv.1,z _ hv.2]
    simp
  have Q : r102OscModQuadratic hb a w f tf=0 := by
    apply Lp.ext
    filter_upwards [ac, r102_original_modulated_probe_quadratic_ae hb a w f tf,
      Lp.coeFn_zero (α:=ℝ×ℝ) (E:=ℝ) (p:=2) (μ:=clock2)] with v hv hQ h0
    rw [hQ,h0,z _ hv.1,z _ hv.2]
    simp
  change a • probeMark hb w+ε • r102OscModLinear hb a w f tf+
     ε^2 • r102OscModQuadratic hb a w f tf=_
  simp only [L,Q,smul_zero,add_zero]

theorem r102_slab_endpoint_excess {β : ℝ} (hb : 0<β)
    (n : ℕ) (Γ a w ε b : ℝ) (B : Kern) (h : b=0 ∨ b=1) :
    r102GenericTwoSlabExcess n Γ hb a w b ε B=0 := by
  unfold r102GenericTwoSlabExcess
  rw [r102_slab_endpoint_modulated_mark hb a w ε b h]
  rcases h with rfl | rfl <;>
    simp [Fin.sum_univ_two,r102IntervalSlabWeights,r102StaticOscModOffset,r102IntervalSlabValues]

#print axioms r102_slab_static_mark_eq_offset
#print axioms r102_slab_clock_normalization
#print axioms r102_slab_coupling_positive
#print axioms r102_slab_endpoint_modulated_mark
#print axioms r102_slab_endpoint_excess
end SK
