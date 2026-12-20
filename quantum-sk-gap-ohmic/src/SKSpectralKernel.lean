module
public import SKGibbsLag

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

theorem all_lag_limit (hb : 0 < β) {u : ℕ → SpectrumP} (hu : ∀ n, NonnegFreq (u n))
    (hv : NonnegFreq ν)
    (h : ∀ t ∈ Ioo 0 β, Tendsto (fun n => thermalLag β (u n) t) atTop (𝓝 (thermalLag β ν t))) :
    Tendsto u atTop (𝓝 ν) := by
  obtain ⟨w,a,b⟩ := dense_lag_limit hb (thermal_normal hb hv) hu
    (Set.Subset.refl _) subset_closure h
  have e : ν = w := ProbabilityMeasure.toMeasure_injective
    (a.2 _ ⟨inferInstance,hv,fun _ _ => rfl⟩)
  exact e.symm ▸ b

theorem bond_lag_cont (hn : 0 < n) (Γ β t : ℝ) :
    Continuous (fun J => thermalLag β (bondSpectrum hn Γ β J) t) := by
  have a : Continuous (fun J : Bonds n => Micro.C (potential J) Γ β t) := by
    unfold Micro.C
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    simp only [Micro.corr,gibbs_formula,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
    apply Continuous.mul
    · exact ((energy_cont Γ _).matrix_trace).inv₀ (fun J => by
        rw [Z_trace (basis (potential J) Γ)]
        exact Complex.ofReal_ne_zero.mpr (partition_pos _ _).ne')
    · apply Continuous.matrix_trace
      repeat' first | exact energy_cont _ _ | exact continuous_const | apply Continuous.mul
  simpa only [Function.comp_def,← spectrum_kms hn,Complex.ofReal_re,bondSpectrum] using
    Complex.continuous_re.comp a

theorem bond_spectrum_cont (hn : 0 < n) (Γ : ℝ) (hb : 0 < β) :
    Continuous (bondSpectrum hn Γ β) := by
  refine continuous_iff_continuousAt.mpr fun J => tendsto_nhds_iff_seq_tendsto.mpr fun u h =>
    all_lag_limit hb (fun _ => spectrum_support hn _ _ _) (spectrum_support hn _ _ _)
      (fun t _ => ((bond_lag_cont hn Γ β t).tendsto J).comp h)

theorem kernel_meas {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {f : X → SpectrumP} (hf : Continuous f) : Measurable (fun x => (f x : Measure ℝ)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq (α := ℝ)) isPiSystem_isOpen ?_
  intro s hs
  exact (lowerSemicontinuous_iff_le_liminf.mpr fun x =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hf.tendsto x) hs).measurable

theorem ordered_spectrum_meas (hn : 0 < n) (Γ : ℝ) (hb : 0 < β) :
    Measurable (fun g => (orderedSpectrum hn Γ β g : Measure ℝ)) := by
  simp_rw [original_spectrum]
  exact (kernel_meas (bond_spectrum_cont hn Γ hb)).comp (measurable_pi_lambda _ coupling_meas)

theorem ordered_spectrum_cont (hn : 0 < n) (Γ : ℝ) (hb : 0 < β) :
    Continuous (orderedSpectrum hn Γ β) := by
  rw [funext (original_spectrum hn Γ β)]
  exact (bond_spectrum_cont hn Γ hb).comp (continuous_pi fun i => by unfold coupling;fun_prop)

-- REPORTS
end SK
end
end
#check SK.all_lag_limit
#print axioms SK.all_lag_limit
#check SK.bond_lag_cont
#print axioms SK.bond_lag_cont
#check SK.bond_spectrum_cont
#print axioms SK.bond_spectrum_cont
#check SK.kernel_meas
#print axioms SK.kernel_meas
#check SK.ordered_spectrum_meas
#print axioms SK.ordered_spectrum_meas
#check SK.ordered_spectrum_cont
#print axioms SK.ordered_spectrum_cont
