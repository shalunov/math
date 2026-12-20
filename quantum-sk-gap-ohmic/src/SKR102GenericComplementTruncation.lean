module

public import SKR102OriginalFixedGenericSelection

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK
open SKPressureContact

/-- Actual fixed-volume, two-slab trace excess in original normalized log
 pressure. The unchanged physical background is the variable B. -/
def r102GenericTwoSlabExcess (n : ℕ) (Γ : ℝ) {β : ℝ} (hb : 0<β)
    (a w b ε : ℝ) (B : Kern) : ℝ :=
  (physicalPressure n Γ β (B+r102OscModMark hb a w ε (r102IntervalModulation 0 b)
    (r102_interval_modulation_tame 0 b)) -
    physicalPressure n Γ β (B+a • probeMark hb w)) -
  ∑ i,r102IntervalSlabWeights 0 b i * (physicalPressure n Γ β
    (B+a • probeMark hb w+r102StaticOscModOffset a (r102IntervalSlabValues 0 b i) ε •
      probeMark hb w) - physicalPressure n Γ β (B+a • probeMark hb w))

/-- No oscillator spectral input: exact finite physical pressure is
 1-Lipschitz in the additive reference mark, hence this excess is continuous
 for fixed n > 0, even when the marked bath is infinite. -/
theorem r102_generic_two_slab_excess_continuous {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {n : ℕ} (hn : 0<n) (a w b ε : ℝ) :
    Continuous (r102GenericTwoSlabExcess n Γ hb a w b ε) := by
  have c : Continuous (physicalPressure n Γ β) := (quenched_lip hn hg hb 1 0).continuous
  unfold r102GenericTwoSlabExcess
  fun_prop

/-- Truncate the actual positive bath after removing exactly mode i.
 Includes base mark K unchanged; no positivity is demanded of K. -/
def R102DensePresentGenericFamily.finiteOther {Γ β α : ℝ} {K : Kern} {hb : 0<β}
    (f : R102DensePresentGenericFamily (Γ:=Γ) hb K α) (i N : ℕ) : Kern :=
  K+∑ j∈Finset.range N, if j=i then (0:Kern) else f.strength j • probeMark hb (f.freq j)

theorem r102_generic_finite_other_tendsto {Γ β α : ℝ} {K : Kern} {hb : 0<β}
    (f : R102DensePresentGenericFamily (Γ:=Γ) hb K α) (i : ℕ) :
    Tendsto (f.finiteOther i) atTop (𝓝 (f.other i)) := by
  have h := ((f.other_sum i).tendsto_sum_nat).const_add K
  unfold R102DensePresentGenericFamily.finiteOther
  simpa only [add_sub_cancel] using h

/-- Finite positive complementary bath -> full actual summable bath, at
 same n, slab b, amplitude ε. The cutoff can depend on ε and n; one
 does NOT exchange eventual-ε or eventual-n windows with the cutoff.
 In particular a finite operator inequality at *all* n, ε, and cutoffs
 supplies the premise immediately. -/
theorem r102_generic_original_two_slab_of_finite_complements
    {Γ β α : ℝ} (hg : 0≤Γ) (hb : 0<β) {K : Kern}
    (f : R102DensePresentGenericFamily (Γ:=Γ) hb K α) (i : ℕ) (b : ℝ)
    (fin : ∀ᶠ ε : ℝ in 𝓝 0,∀ᶠ n : ℕ in atTop,∀ᶠ N : ℕ in atTop,
      r102GenericTwoSlabExcess n Γ hb (f.strength i) (f.freq i) b ε (f.finiteOther i N)≤0) :
    R102OriginalTwoSlabPressureBound Γ β hb (f.other i) (f.strength i) (f.freq i) b := by
  filter_upwards [fin] with ε hε
  filter_upwards [hε,eventually_gt_atTop 0] with n hN hn
  have c := r102_generic_two_slab_excess_continuous hg hb hn (f.strength i) (f.freq i) b ε
  exact sub_nonpos.mp (le_of_tendsto (c.continuousAt.tendsto.comp (r102_generic_finite_other_tendsto f i)) hN)

#print axioms r102_generic_two_slab_excess_continuous
#print axioms r102_generic_finite_other_tendsto
#print axioms r102_generic_original_two_slab_of_finite_complements
end SK
