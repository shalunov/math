module

public import SKColdPicardPositiveTrace
public import SKOriginalCommonRatePRing
public import SKFockPhysicalSpinTrace

@[expose] public section


noncomputable section
open MeasureTheory Set Marked Passive Transfer
open scoped Classical ENNReal BigOperators
namespace SKCold
open SK.PhysicalRenewal.Mehl

/-- The source Gaussian modes use the exact oscillator amplitudes of
the literal finite cutoff, so their bare time bath is the cutoff's
original, ordered bare kernel, not just an equal susceptibility. -/
theorem originalBareTime_eq_canonical_cutoff (σ : Measure ℝ) (n : ℕ) :
    originalBareTime (SKFock.cutoffGrid n) (SKFock.oscillatorCoupling σ n)=
      SKFock.bareTime σ n := by
  funext t
  unfold originalBareTime SKFock.bareTime
  apply Finset.sum_congr rfl
  intro l _
  rw [SKFock.oscillatorCoupling,Real.sq_sqrt]
  exact measureReal_nonneg

/-- Exact positive-time normalized Markov loop match to the particular
literal finite oscillator cutoff's full Gibbs spin lag. This holds for
every exact finite-cutoff frame; it does not require positivity or
strictness tests on the *infinite* measure from which it was cut. -/
theorem original_cutoff_positive_gibbs_spin_lag
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (σ : Measure ℝ) (n : ℕ)
    (b : SKFock.CutoffGround σ Γ n) {β t : ℝ}
    (hβ : 0<β) (ht : 0<t) (hT : t<β/2) :
    physicalCyclicResponse μ β (SKFock.bareTime σ n) t=b.gibbsSpinLag β t := by
  let Ω := SKFock.cutoffGrid n
  let q := SKFock.oscillatorCoupling σ n
  let hΩ : ∀ j,0<Ω j := SKFock.cutoffGrid_pos n
  have hb (i : b.I) : ∃ u : SKFock.bathDomain Ω,
      (u : SKFock.Fock (SKFock.CutoffModes n))=b.basis i ∧
      SKFock.coupled Ω hΩ Γ q u=b.energy i • b.basis i :=
    ⟨b.vec i,b.vec_exact i,b.eigen i⟩
  have hTA : |t|≤β/2 := by rw [abs_of_pos ht]; exact hT.le
  have h1 := original_finite_mode_physical_spin_lag_matches_RateP hΩ
    prior hΓ hβ ⟨ht,hT⟩ q
  have h2 := original_actual_folded_clock_spin_lag hΩ Γ q b.basis b.energy hb hβ hTA
  have h3 := (SKFock.original_fock_spin_insertions_trace Ω hΩ Γ q b.basis b.energy
    b.vec b.vec_exact b.eigen (originalEigenvalue_floor hΩ Γ q b.basis b.energy hb)
    hβ (abs_nonneg t) (by linarith : |t|≤β)).2
  have hBath : originalBareTime Ω q=SKFock.bareTime σ n :=
    originalBareTime_eq_canonical_cutoff σ n
  rw [hBath] at h1
  exact h1.symm.trans (h2.symm.trans h3)

/-- The literal finite marked Feynman–Kac gate is a theorem, using
the checked common normalization and actual original cutoff spin
trace. The original positive-mark theorem is used only on the
strict interior; the established RateP reflection handles the other
half without needing a seam or a zero-time hypothesis. -/
theorem canonicalPicardMarkedGibbsGate_original
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) : CanonicalPicardMarkedGibbsGate μ Γ := by
  apply canonicalPicardMarkedGibbsGate_of_positive_exact_trace prior hΓ
  intro σ n _ β hβ t ht hT
  exact original_cutoff_positive_gibbs_spin_lag prior hΓ (σ : Measure ℝ) n
    (canonicalPicardExactFrame (σ : Measure ℝ) Γ n) hβ ht hT

end SKCold
#print axioms SKCold.originalBareTime_eq_canonical_cutoff
#print axioms SKCold.original_cutoff_positive_gibbs_spin_lag
#print axioms SKCold.canonicalPicardMarkedGibbsGate_original
