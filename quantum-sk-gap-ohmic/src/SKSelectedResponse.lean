module
public import SKHarmonicTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {D : Kern}

theorem tested_cap_response (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (t : ∀ w : ℝ, 0 < w → ∃ Y, PhysicalCap Γ hb (physicalF Γ β) w Y ∧ harmonicRowTest Γ γ hb w Y)
    (s : ∀ w : ℝ, 0 < w → ∀ Y, PhysicalCap Γ hb (physicalF Γ β) w Y →
      ringFixed Γ β (ringField β 1 Y) Y → Y = D)
    {M : ℝ} (l : ∃ᶠ r in 𝓝[<] (1:ℝ), ∃ Y ∈ ampCenters Γ β r, ‖Y-D‖ ≤ M*|r-1|) :
    D ∈ optimizerSet β (physicalF Γ β) 0 ∧ ringState Γ β 1 D ∧
    Tendsto (pairMoment Γ β 1) atTop (𝓝 0) ∧
    Tendsto (diagonalMoment Γ β) atTop (𝓝 (‖D‖^2)) ∧

    PhysicalCenter hg hb D ∧ Tendsto (meanSquareBlock Γ β D) atTop (𝓝 0) ∧
    ∃ c ν, FixedLag hg hb c ∧ NormalLag β c ∧
      (fun y : ℝ × ℝ => c |β*y.1-β*y.2|) =ᵐ[clock2] D ∧ SpectralLimit β c ν ∧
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
  obtain ⟨d,p,r,u⟩ := contact_and_probes hg hb h t s
  exact ⟨d,r,left_cap_physical hg hb d p.ge l (fun w hw Y y => u w hw Y y.1)⟩

theorem measured_least_response (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (t : ∀ w : ℝ, 0 < w → ∃ Y, PhysicalCap Γ hb (physicalF Γ β) w Y ∧ harmonicRowTest Γ γ hb w Y)
    (s : ∀ w : ℝ, 0 < w → ∀ Y, PhysicalCap Γ hb (physicalF Γ β) w Y →
      ringFixed Γ β (ringField β 1 Y) Y → Y = D)
    (m : ∀ Y ∈ optimizerSet β (physicalF Γ β) 0, ‖D‖^2 ≤ ‖Y‖^2) :
    D ∈ optimizerSet β (physicalF Γ β) 0 ∧ ringState Γ β 1 D ∧
    Tendsto (diagonalMoment Γ β) atTop (𝓝 (‖D‖^2)) ∧

    PhysicalCenter hg hb D ∧ Tendsto (meanSquareBlock Γ β D) atTop (𝓝 0) ∧
    ∃ c ν, FixedLag hg hb c ∧ NormalLag β c ∧
      (fun y : ℝ × ℝ => c |β*y.1-β*y.2|) =ᵐ[clock2] D ∧ SpectralLimit β c ν ∧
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
  obtain ⟨d,_,r,u⟩ := contact_and_probes hg hb h t s
  have a := cap_inequality hg hb (D:=D) (fun w hw Y y => u w hw Y y.1)
  have b := moment_sandwich (probe_passage hg hb (probe_suppression hg a))
    (floor_on_contacts hg hb (physicalF_exact hg hb) m)
  have c := pressure_selects hg a b
  exact ⟨d,r,b,c,strong_center c,unmarked_response hg a b⟩

-- REPORTS
end SK
end
end
#check SK.tested_cap_response
#print axioms SK.tested_cap_response
#check SK.measured_least_response
#print axioms SK.measured_least_response
