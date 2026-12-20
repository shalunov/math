module
public import SKProbeSecant

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}
variable {z : GridSpace β} {f : ℝ × ℝ → ℝ} {K : Kern}

def wardMass (ν : SpectrumP) := ∫⁻ x, ENNReal.ofReal (x^2) ∂(ν : Measure ℝ)

theorem finite_ward (hn : 0 < n) (d : Cube n → ℝ) (Γ β : ℝ) :
    wardMass (gibbsSpectrum hn d Γ β) = ENNReal.ofReal (4*Γ^2) := by
  let : NeZero n := ⟨hn.ne'⟩
  have i : Integrable (fun x => x^2) (folded d Γ β Z) := by
    unfold folded siteLaw mix atoms
    exact integrable_finsetSum_measure.mpr fun _ _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  exact (ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun x => sq_nonneg x)).symm.trans
    (congrArg ENNReal.ofReal (second_integral d Γ β abs sq_abs))

theorem mean_ward (hn : 0 < n) (Γ : ℝ) (hb : 0 < β) :
    wardMass (meanSpectrum hn Γ hb) = ENNReal.ofReal (4*Γ^2) := by
  unfold wardMass meanSpectrum mixture
  erw [ProbabilityMeasure.coe_mk,Measure.lintegral_bind (f := fun x : ℝ => ENNReal.ofReal (x^2)) (ordered_spectrum_meas hn Γ hb).aemeasurable
    (measurable_id.pow_const 2).ennreal_ofReal.aemeasurable]
  change (∫⁻ g : Sample n, wardMass (gibbsSpectrum hn (energy g) Γ β) ∂disorder n) = _
  simp only [finite_ward,lintegral_const,measure_univ,mul_one]

theorem ward_closed {u : ℕ → SpectrumP} (l : Tendsto u atTop (𝓝 ν))
    (b : ∀ k, wardMass (u k) ≤ ENNReal.ofReal (4*Γ^2)) :
    wardMass ν ≤ ENNReal.ofReal (4*Γ^2) := by
  have a := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (ν : Measure ℝ)) (μs := fun k => (u k : Measure ℝ))
    (f := fun x => x^2) (by fun_prop) (fun x => sq_nonneg x)
    (fun _ ho => ProbabilityMeasure.le_liminf_measure_open_of_tendsto l ho)
  exact a.trans (liminf_le_of_le (h := fun _ e => by
    obtain ⟨k,hk⟩ := e.exists
    exact hk.trans (b k)))

theorem ward_integrable (h : wardMass ν ≤ ENNReal.ofReal (4*Γ^2)) :
    Integrable (fun x => x^2) (ν : Measure ℝ) ∧ (∫ x, x^2 ∂(ν : Measure ℝ)) ≤ 4*Γ^2 := by
  have i : Integrable (fun x => x^2) (ν : Measure ℝ) := by
    refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg x)]
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  refine ⟨i,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg x) i.1]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem mean_ward_limit (pos : ∀ k, 0 < N k)
    (l : Tendsto (fun k => meanSpectrum (pos k) Γ hb) atTop (𝓝 ν)) :
    wardMass ν ≤ ENNReal.ofReal (4*Γ^2) :=
  ward_closed l fun k => (mean_ward (pos k) Γ hb).le

-- REPORTS
end SK
end
end
#check SK.finite_ward
#print axioms SK.finite_ward
#check SK.mean_ward
#print axioms SK.mean_ward
#check SK.ward_closed
#print axioms SK.ward_closed
#check SK.ward_integrable
#print axioms SK.ward_integrable
#check SK.mean_ward_limit
#print axioms SK.mean_ward_limit
