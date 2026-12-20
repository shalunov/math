module
public import SKCircleSlope

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β : ℝ} {F : Kern → ℝ} {K D : Kern}

theorem norm_difference_pass (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : HasDerivAt (ampLimit Γ β) (β^2/2 * ‖K‖^2) 1) :
    Tendsto (fun n => diagonalMoment Γ β n - pairMoment Γ β 1 n) atTop (𝓝 (‖K‖^2)) := by
  have p : β^2/2 ≠ 0 := by positivity
  have t := (amp_derivative_pass hg hb h).div_const (β^2/2)
  rw [mul_div_cancel_left₀ _ p] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [(amplitude_derivative hg hb hn 1).deriv,mul_one,one_sameMoment,mul_div_cancel_left₀ _ p]

theorem moment_from_amplitude (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : HasDerivAt (ampLimit Γ β) (β^2/2 * ‖K‖^2) 1) : MomentFloor Γ β K := by
  intro x hx
  filter_upwards [(norm_difference_pass hg hb h).eventually (lt_mem_nhds hx)] with n hn
  exact hn.trans_le (sub_le_self _ (pair_nonnegative ..))

theorem original_pair_closure (hg : 0 ≤ Γ) (hb : 0 < β) (f : CorrectedLimit Γ β F)
    (p : ProbeContacts hb F K) (h : HasDerivAt (ampLimit Γ β) (β^2/2 * ‖K‖^2) 1) :
    Tendsto (diagonalMoment Γ β) atTop (𝓝 (‖K‖^2)) ∧
    Tendsto (pairMoment Γ β 1) atTop (𝓝 0) := by
  have a := moment_sandwich (probe_passage hg hb (probe_suppression hg (contact_secants hg f p)))
    (moment_from_amplitude hg hb h)
  refine ⟨a,?_⟩
  have d := a.sub (norm_difference_pass hg hb h)
  rw [sub_self] at d
  exact d.congr (fun n => sub_sub_cancel _ _)

def physicalF (Γ β : ℝ) (X : Kern) :=
  limUnder atTop (fun n => correctedPressure n Γ β 1 X)

theorem physicalF_exact (hg : 0 ≤ Γ) (hb : 0 < β) : CorrectedLimit Γ β (physicalF Γ β) := by
  obtain ⟨F,h⟩ := original_corrected_limit hg hb
  intro X
  rw [physicalF,(h X).limUnder_eq]
  exact h X

theorem ring_to_physical (hg : 0 ≤ Γ) (hb : 0 < β) {C : ℝ → Kern} {M : ℝ}
    (s : ∀ᶠ t in 𝓝 (1:ℝ), ringState Γ β t (C t) ∧ ‖C t-C 1‖ ≤ M * |t-1|)
    (p : ProbeContacts hb (physicalF Γ β) (C 1)) :
    Tendsto (pairMoment Γ β 1) atTop (𝓝 0) ∧
    Tendsto (diagonalMoment Γ β) atTop (𝓝 (‖C 1‖^2)) ∧

    PhysicalCenter hg hb (C 1) ∧ Tendsto (meanSquareBlock Γ β (C 1)) atTop (𝓝 0) ∧
    ∃ c ν, FixedLag hg hb c ∧ NormalLag β c ∧
      (fun y : ℝ × ℝ => c |β*y.1-β*y.2|) =ᵐ[clock2] C 1 ∧ SpectralLimit β c ν ∧
      c 0 = 1 ∧ c β = 1 ∧ (∀ t ∈ Icc 0 β, c (β-t) = c t) ∧
      (∀ t ∈ Icc 0 β, (c t : ℂ) = ∫ x, Micro.kms β t x ∂(ν : Measure ℝ)) ∧
      (Integrable (fun x => x^2) (ν : Measure ℝ) ∧ (∫ x, x^2 ∂(ν : Measure ℝ)) ≤ 4*Γ^2) ∧
      (∀ t ∈ Icc 0 β, Tendsto (fun n => ∫ g : Sample n, (∫ p, (Q p 0 t-c t)^2
        ∂gibbsLoops (energy g) Γ β) ∂disorder n) atTop (𝓝 0)) ∧
      ∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ pos : ∀ k, 0 < N k,
        (∀ t ∈ Icc 0 β, NearReal (fun k => bondLaw (N k))
          (fun k J => thermalLag β (bondSpectrum (pos k) Γ β J) t) (c t)) ∧
        WeakInProb (fun k => bondLaw (N k)) (fun k => bondSpectrum (pos k) Γ β) ν ∧
        Tendsto (fun k => meanSpectrum (pos k) Γ hb) atTop (𝓝 ν) := by
  have f := physicalF_exact hg hb
  have h := circle_derivative hg hb s
  obtain ⟨a,b⟩ := original_pair_closure hg hb f p h
  exact ⟨b,a,pressure_to_response hg f p (moment_from_amplitude hg hb h)⟩

-- REPORTS
end SK
end
end
#check SK.norm_difference_pass
#print axioms SK.norm_difference_pass
#check SK.moment_from_amplitude
#print axioms SK.moment_from_amplitude
#check SK.original_pair_closure
#print axioms SK.original_pair_closure
#check SK.physicalF_exact
#print axioms SK.physicalF_exact
#check SK.ring_to_physical
#print axioms SK.ring_to_physical
