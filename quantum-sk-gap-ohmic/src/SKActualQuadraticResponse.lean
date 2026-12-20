module
public import SKOptimalLeftModulus
public import SKMatchedResponse

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β γ : ℝ} {D : Kern}

/-- Test only the directional cap, not equality of all maximizing kernels.
The chosen D is required to dominate one actual physical cap at each
positive frequency; every other cap has the same directional maximum. -/
def ActualProbeCapDominance (Γ : ℝ) (hb : 0 < β) (D : Kern) : Prop :=
  ∀ w : ℝ, 0 < w → ∃ Y, PhysicalCap Γ hb (physicalF Γ β) w Y ∧
    oscProbe β Y w ≤ oscProbe β D w

theorem actual_cap_compare_of_one_per_probe (hb : 0 < β)
    (h : ActualProbeCapDominance Γ hb D) :
    ∀ w : ℝ, 0 < w → ∀ Y, PhysicalCap Γ hb (physicalF Γ β) w Y →
      oscProbe β Y w ≤ oscProbe β D w := by
  intro w hw Y y
  obtain ⟨Z,z,q⟩ := h w hw
  exact (z.2.1 Y y.1).trans q

/-- Exact fixed-temperature law of the original *unmarked* Hamiltonian.
The positive marks are used to select it, not put into the output law. -/
def ExactFixedBetaPhysicalLaw (hg : 0 ≤ Γ) (hb : 0 < β) (D : Kern) : Prop :=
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
        Tendsto (fun k => meanSpectrum (pos k) Γ hb) atTop (𝓝 ν)

/-- Exact fixed-beta downstream endpoint with only one same-center scalar
lower bound at amplitude one, an arbitrarily small quadratic actual
optimizer error from the left, and directional probe dominance. -/
theorem original_physical_of_quadratic_and_probe_dominance (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    (r : ActualLeftFieldQuadratic Γ β D)
    (p : ActualProbeCapDominance Γ hb D) :
    ExactFixedBetaPhysicalLaw hg hb D := by
  have h := left_secants_of_optimal_field_quadratic hg hb d l r
  have q := cap_inequality hg hb (actual_cap_compare_of_one_per_probe hb p)
  have a := exact_sharp_left_pair hg hb h (probe_passage hg hb (probe_suppression hg q))
  have c := pressure_selects hg q a.2
  exact ⟨a.1,a.2,c,strong_center c,unmarked_response hg q a.2⟩

/-- Pass8 can certify the base lower bound from one tested cap at the
same D. The other probes only need directional dominance, not their
own scalar test or identification of the maximizing kernel. -/
theorem original_physical_of_one_tested_base_cap (hg : 0 ≤ Γ) (hb : 0 < β)
    (hγ : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (d : ∃ w : ℝ, 0 < w ∧ PhysicalCap Γ hb (physicalF Γ β) w D ∧
      (matchedRowTest Γ β γ D ∨ harmonicRowTest Γ γ hb w D))
    (r : ActualLeftFieldQuadratic Γ β D)
    (p : ActualProbeCapDominance Γ hb D) :
    ringState Γ β 1 D ∧ ExactFixedBetaPhysicalLaw hg hb D := by
  obtain ⟨w,_,c,t⟩ := d
  have s := t.elim (selected_state hg hb hγ c.1) (cap_ring_state hg hb hγ c)
  exact ⟨s.2,original_physical_of_quadratic_and_probe_dominance hg hb c.1 s.1.ge r p⟩


/-- The slope rate can be supplied by the L¹ rate plus qualitative
uniform convergence at the exact same nearby optimizing contacts. -/
theorem original_physical_of_tested_base_and_l1_uniform (hg : 0 ≤ Γ) (hb : 0 < β)
    (hγ : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (d : ∃ w : ℝ, 0 < w ∧ PhysicalCap Γ hb (physicalF Γ β) w D ∧
      (matchedRowTest Γ β γ D ∨ harmonicRowTest Γ γ hb w D))
    (r : ActualLeftL1Uniform Γ β D)
    (p : ActualProbeCapDominance Γ hb D) :
    ringState Γ β 1 D ∧ ExactFixedBetaPhysicalLaw hg hb D :=
  original_physical_of_one_tested_base_cap hg hb hγ d (actual_left_field_quadratic_of_l1_uniform r) p

end SK
end
end
#print axioms SK.actual_cap_compare_of_one_per_probe
#print axioms SK.original_physical_of_quadratic_and_probe_dominance
#print axioms SK.original_physical_of_one_tested_base_cap
#print axioms SK.original_physical_of_tested_base_and_l1_uniform
