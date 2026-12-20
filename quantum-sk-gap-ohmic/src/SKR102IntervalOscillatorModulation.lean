module

public import SKR102ModulatedOriginalFiniteTrace

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK
open SKPressureContact

def r102IntervalModulation (l r : ℝ) (t : ℝ) :=
  (Ioc l r).indicator (fun _=> (1:ℝ)) t - (r-l)

def r102IntervalSlabWeights (l r : ℝ) (i : Fin 2) : ℝ :=
  if i=0 then r-l else 1-(r-l)

def r102IntervalSlabValues (l r : ℝ) (i : Fin 2) : ℝ :=
  (if i=0 then 1 else 0)-(r-l)

theorem r102_interval_modulation_tame (l r : ℝ) : Tame (r102IntervalModulation l r) := by
  let J := Ioc l r
  have m : Measurable (J.indicator (fun _=> (1:ℝ))) := measurable_const.indicator measurableSet_Ioc
  exact ⟨m.sub measurable_const,1+|r-l|,fun t=>by
    change |J.indicator (fun _=> (1:ℝ)) t-(r-l)|≤_
    apply (abs_sub _ _).trans
    apply add_le_add_left
    by_cases ht : t∈J
    · rw [indicator_of_mem ht]; norm_num
    · rw [indicator_of_notMem ht]; norm_num⟩

theorem r102_interval_slab_normalizations {l r : ℝ} (h0 : 0≤l) (hlr : l≤r) (h1 : r≤1) :
    (clock (Ioc l r)).toReal = r-l ∧
    (∀ i,0≤r102IntervalSlabWeights l r i) ∧
    (∑ i,r102IntervalSlabWeights l r i)=1 ∧
    (∑ i,r102IntervalSlabWeights l r i*r102IntervalSlabValues l r i)=0 := by
  have hsub : Ioc l r ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc h0 h1
  refine ⟨?_,fun i=>?_,?_,?_⟩
  · rw [clock,Measure.restrict_apply measurableSet_Ioc,Set.inter_eq_left.mpr hsub,
      Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]
  · unfold r102IntervalSlabWeights
    split <;> linarith
  · simp [Fin.sum_univ_two,r102IntervalSlabWeights]
  · simp [Fin.sum_univ_two,r102IntervalSlabWeights,r102IntervalSlabValues]
    ring

theorem r102_interval_modulation_actual_mean_zero {l r : ℝ}
    (h0 : 0≤l) (hlr : l≤r) (h1 : r≤1) :
    ∫ t,r102IntervalModulation l r t ∂clock=0 := by
  unfold r102IntervalModulation
  rw [integral_sub ((integrable_const _).indicator measurableSet_Ioc) (integrable_const _),
    integral_indicator_const _ measurableSet_Ioc,integral_const,smul_eq_mul,smul_eq_mul,
    probReal_univ,mul_one,one_mul]
  change (clock (Ioc l r)).toReal-(r-l)=0
  rw [(r102_interval_slab_normalizations h0 hlr h1).1,sub_self]

/-- The exact two-slab receiver, after choosing the given interval's
positive length and complementary length. The remaining analytic
input is the finite same-Gibbs-operator two-slab inequality. -/
theorem r102_interval_original_finite_trace_to_contact_pairing_zero
    {Γ β a w l r : ℝ} (hg : 0≤Γ) (hb : 0<β) (h0 : 0≤l) (hlr : l≤r) (h1 : r≤1)
    {B Y : Kern}
    (hGen : CommonProbes β (physicalF Γ β) (B+a • probeMark hb w))
    (opt : Y∈optimizerSet β (physicalF Γ β) (B+a • probeMark hb w))
    (hFiniteTrace : ∀ᶠ ε : ℝ in 𝓝 0, ∀ᶠ n in atTop,
      physicalPressure n Γ β (B+r102OscModMark hb a w ε (r102IntervalModulation l r)
        (r102_interval_modulation_tame l r))-
        physicalPressure n Γ β (B+a • probeMark hb w) ≤
      ∑ i,r102IntervalSlabWeights l r i *
        (physicalPressure n Γ β
          (B+a • probeMark hb w+
            r102StaticOscModOffset a (r102IntervalSlabValues l r i) ε • probeMark hb w)-
          physicalPressure n Γ β (B+a • probeMark hb w))) :
    inner ℝ Y (r102OscModLinear hb a w (r102IntervalModulation l r)
      (r102_interval_modulation_tame l r))=0 :=
  r102_modulated_original_finite_trace_to_contact_pairing_zero hg hb
    (r102_interval_modulation_tame l r) hGen opt (r102IntervalSlabWeights l r)
    (r102IntervalSlabValues l r) (r102_interval_slab_normalizations h0 hlr h1).2.2.2 hFiniteTrace

#print axioms SK.r102_interval_slab_normalizations
#print axioms SK.r102_interval_modulation_actual_mean_zero
#print axioms SK.r102_interval_original_finite_trace_to_contact_pairing_zero
end SK

