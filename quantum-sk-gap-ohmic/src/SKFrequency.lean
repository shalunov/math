module
public import SKPinnedBridge

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}

abbrev SpectrumP := ProbabilityMeasure ℝ
abbrev CompactP := ProbabilityMeasure CompactX
def NonnegFreq (ν : SpectrumP) := ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x
def thermalLag (β : ℝ) (ν : SpectrumP) (u : ℝ) := ∫ x, thermal β u x ∂(ν : Measure ℝ)
def compactLag (β : ℝ) (ρ : CompactP) (u : ℝ) :=
  ∫ x, testK (u/β) x ∂(ρ : Measure CompactX)
def atFinite (ρ : CompactP) := ∀ᵐ x ∂(ρ : Measure CompactX), 0 < x.val

def freqX (β x : ℝ) : CompactX :=
  ⟨Real.exp (min (-β*x) 0),(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (min_le_right _ _)⟩

theorem freqX_cont (β : ℝ) : Continuous (freqX β) := by
  unfold freqX
  exact Continuous.subtype_mk (by fun_prop) _

def compactify (β : ℝ) (ν : SpectrumP) : CompactP := ν.map (freqX_cont β).measurable.aemeasurable
def decode (β : ℝ) (ρ : CompactP) : SpectrumP := ρ.map (fromX_meas β).aemeasurable

theorem freq_inverse (hb : 0 < β) {x : ℝ} (hx : 0 ≤ x) : fromX β (freqX β x) = x := by
  simp only [fromX,freqX,Real.log_exp,min_eq_left (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hb.le) hx)]
  field_simp

theorem decode_compact (hb : 0 < β) (h : NonnegFreq ν) : decode β (compactify β ν) = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [decode,ProbabilityMeasure.toMeasure_map,compactify,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (fromX_meas β) (freqX_cont β).measurable,
    Measure.map_congr (show fromX β ∘ freqX β =ᵐ[(ν : Measure ℝ)] id from
      h.mono fun _ hx => freq_inverse hb hx),Measure.map_id]

theorem decode_support (hb : 0 < β) (ρ : CompactP) : NonnegFreq (decode β ρ) := by
  rw [NonnegFreq,decode,ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff (fromX_meas β).aemeasurable measurableSet_Ici).mpr
    (Eventually.of_forall fun x => div_nonneg
      (neg_nonneg.mpr (Real.log_nonpos x.property.1 x.property.2)) hb.le)

theorem decode_cont (β : ℝ) (h : atFinite ρ) : ContinuousAt (decode β) ρ := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  let V := fromX β ⁻¹' U
  have e : V =ᵐ[(ρ : Measure CompactX)] interior V := by
    filter_upwards [h] with x hx
    apply propext
    refine ⟨fun p => ?_,fun q => interior_subset (s := V) q⟩
    have f : ContinuousAt (fromX β) x :=
      ((continuous_subtype_val.continuousAt.log hx.ne').neg).div_const _
    exact mem_interior_iff_mem_nhds.mpr (f.preimage_mem_nhds (hU.mem_nhds p))
  have eq (q : CompactP) : (decode β q : Measure ℝ) U = (q : Measure CompactX) V := by
    rw [decode,ProbabilityMeasure.toMeasure_map,Measure.map_apply (fromX_meas β) hU.measurableSet]
  simp_rw [eq]
  rw [measure_congr e]
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (μ := ρ) tendsto_id isOpen_interior).trans
      (liminf_le_liminf (Eventually.of_forall fun _ => measure_mono interior_subset))

-- REPORTS
end SK
end
end
#check SK.freqX_cont
#print axioms SK.freqX_cont
#check SK.freq_inverse
#print axioms SK.freq_inverse
#check SK.decode_compact
#print axioms SK.decode_compact
#check SK.decode_support
#print axioms SK.decode_support
#check SK.decode_cont
#print axioms SK.decode_cont
