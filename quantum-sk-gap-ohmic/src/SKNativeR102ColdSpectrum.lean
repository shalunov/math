module
public import SKNativeColdCompactSpectra
public import SKPhysicalLaw
public import SKWardPassage
public import SKColdCanonicalIterateDirect

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical Topology
namespace SK
open SKCold SKCold.Winding

theorem cold_canonical_unit_value {μ : Measure PathP} [IsProbabilityMeasure μ]
    {C : ColdIterBath} (hFix : ∀ t,(physicalFreeLineUpdate μ C).val t=C.val t) :
    C.val 0=1 := by
  exact (hFix 0).symm.trans (physicalFreeLineUpdate_at_zero (μ:=μ) C)

/-- Normalize the actual canonical spectral witness, rather than give
the cold law an arbitrary probability normalization. Its positive
frequency support supplies the no-elastic-atom conclusion. -/
theorem cold_canonical_spectral_witness {C : ℝ→ℝ} (hC : Transfer.Spectral C)
    (h0 : C 0=1) :
    ∃ ν : SpectrumP, NonnegFreq ν ∧
      (ν : Measure ℝ) {0}=0 ∧ ∀ t≥0,C t=coldLaplaceLag ν t := by
  obtain ⟨σ,hf,hp,hrepr⟩ := hC
  have hs : σ univ=1 := by
    have h := congrFun hrepr 0
    change C 0 = ∫ w : ℝ,Real.exp (-w*|0|) ∂σ at h
    have hReal : (σ univ).toReal=1 := by
      simpa [h0,measureReal_def] using h.symm
    rw [←ENNReal.ofReal_toReal (measure_ne_top σ univ),hReal,ENNReal.ofReal_one]
  let ν : SpectrumP := ⟨σ,⟨hs⟩⟩
  refine ⟨ν,hp.mono fun _ hw=>hw.le,?_,?_⟩
  · change σ {0}=0
    have hz : {0}⊆ {x : ℝ | ¬ 0<x} := by
      intro x hx
      have h : x=0 := mem_singleton_iff.mp hx
      simp [h]
    exact measure_mono_null hz (ae_iff.mp hp)
  · intro t ht
    rw [hrepr]
    change (∫ w : ℝ,Real.exp (-w*|t|) ∂σ)=(∫ w : ℝ,Real.exp (-t*w) ∂σ)
    apply integral_congr_ae (Eventually.of_forall fun w=>?_ )
    rw [abs_of_nonneg ht]
    congr 1
    ring

/-- Exact ordered spectral statement for the original SK Hamiltonian.
The unresolved many-spin fixed-temperature selection is the single
explicit model interface. For each fixed beta it is passed through
`physical_after_selection`, preserving both original sample laws.
Only afterwards is the weak cold limit taken, using the verified actual
one-site canonical limit and its true Laplace normalization. -/
theorem original_selected_from_cold_lag
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 1<Γ) {C : ℝ→ℝ}
    (hSpec : Transfer.Spectral C) (hC0 : C 0=1)
    (hCold : ∀ t,Tendsto (fun β : ℝ=>physicalCenteredCold prior (zero_lt_one.trans hΓ) β t)
      atTop (𝓝 (C t)))
    (hSelected : ∀ β : ℝ, ∀ hb : 0<β,
      FixedLag (zero_lt_one.trans hΓ).le hb (physicalCircleDepthSup prior (zero_lt_one.trans hΓ) β)) :
    ∃ ν : SpectrumP, NonnegFreq ν ∧ (ν : Measure ℝ) {0}=0 ∧
      (∀ t≥0,C t=coldLaplaceLag ν t) ∧ wardMass ν≤ENNReal.ofReal (4*Γ^2) ∧
      ∃ u : ℝ→SpectrumP,
        (∀ β : ℝ, ∀ hb : 0<β,
          SpectralLimit β (physicalCircleDepthSup prior (zero_lt_one.trans hΓ) β) (u β) ∧
          WeakInProb (fun n : ℕ=>bondLaw (n+1))
            (fun n=>bondSpectrum (Nat.succ_pos n) Γ β) (u β) ∧
          WeakInProb (fun n : ℕ=>disorder (n+1))
            (fun n=>orderedSpectrum (Nat.succ_pos n) Γ β) (u β) ∧
          Tendsto (fun n : ℕ=>meanSpectrum (Nat.succ_pos n) Γ hb) atTop (𝓝 (u β))) ∧
        Tendsto u atTop (𝓝 ν) := by
  classical
  let hΓ0 : 0<Γ := zero_lt_one.trans hΓ
  obtain ⟨ν,hν,hZero,hTrace⟩ := cold_canonical_spectral_witness hSpec hC0
  have hN : Tendsto (fun n : ℕ=>n+1) atTop atTop :=
    tendsto_atTop_mono (fun n=>Nat.le_succ n) tendsto_id
  have hActual (β : ℝ) (hb : 0<β) :
      ∃ m : SpectrumP,
        SpectralLimit β (physicalCircleDepthSup prior hΓ0 β) m ∧
        WeakInProb (fun n : ℕ=>bondLaw (n+1))
          (fun n=>bondSpectrum (Nat.succ_pos n) Γ β) m ∧
        WeakInProb (fun n : ℕ=>disorder (n+1))
          (fun n=>orderedSpectrum (Nat.succ_pos n) Γ β) m ∧
        Tendsto (fun n : ℕ=>meanSpectrum (Nat.succ_pos n) Γ hb) atTop (𝓝 m) := by
    obtain ⟨_,m,hS,_,hJ,hN,hM⟩ := physical_after_selection (hSelected β hb) hN (fun n=>Nat.succ_pos n)
    exact ⟨m,hS,hJ,hN,hM⟩
  let u (β : ℝ) : SpectrumP := if hb : 0<β then (hActual β hb).choose else ν
  have hu (β : ℝ) (hb : 0<β) := (hActual β hb).choose_spec
  have hU (β : ℝ) (hb : 0<β) :
      SpectralLimit β (physicalCircleDepthSup prior hΓ0 β) (u β) ∧
        WeakInProb (fun n : ℕ=>bondLaw (n+1))
          (fun n=>bondSpectrum (Nat.succ_pos n) Γ β) (u β) ∧
        WeakInProb (fun n : ℕ=>disorder (n+1))
          (fun n=>orderedSpectrum (Nat.succ_pos n) Γ β) (u β) ∧
        Tendsto (fun n : ℕ=>meanSpectrum (Nat.succ_pos n) Γ hb) atTop (𝓝 (u β)) := by
    simp only [u,dif_pos hb]
    exact hu β hb
  have hSupp : ∀ᶠ β in atTop,NonnegFreq (u β) :=
    (eventually_gt_atTop (0:ℝ)).mono (fun β hb=>(hU β hb).1.1.support)
  have hLags (t : ℝ) (ht : 0<t) :
      Tendsto (fun β=>thermalLag β (u β) t) atTop (𝓝 (C t)) := by
    apply (hCold t).congr'
    filter_upwards [eventually_gt_atTop (2*t)] with β hβ
    have hb : 0<β := by linarith
    have hh : t ∈ Icc 0 β := ⟨ht.le,by linarith⟩
    have hcent : t∈centeredPeriod β := by
      change -(β/2)≤t ∧ t<β/2
      constructor <;> linarith
    rw [physicalCenteredCold,indicator_of_mem hcent]
    exact (hU β hb).1.1.value _ hh
  have hUν : Tendsto u atTop (𝓝 ν) := by
    apply cold_weak_of_laplace hSupp hν
    intro k
    rcases eq_or_ne k 0 with rfl|hk
    · simp [coldLaplaceLag]
    · have hp : (0:ℝ)<k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hcold := cold_laplace_of_thermal hSupp hLags (k:ℝ) hp.le
      rw [if_neg hp.ne',hTrace _ hp.le] at hcold
      exact hcold
  have hNat : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n=>le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hWard : wardMass ν≤ENNReal.ofReal (4*Γ^2) := by
    apply ward_closed (hUν.comp hNat)
    intro k
    have hb : 0<(k:ℝ)+1 := by positivity
    exact mean_ward_limit (fun n=>Nat.succ_pos n) (hU _ hb).2.2.2
  exact ⟨ν,hν,hZero,hTrace,hWard,u,hU,hUν⟩

/-- Exact size-before-cold assembly on the literal original free-line
Picard law. Spectral class and mass of that canonical law, and physical
unmarked fixed-temperature many-spin selection, are the source inputs. -/
theorem original_selected_r102_to_cold
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 1<Γ)
    (hSpec : Transfer.Spectral (physicalLineLeast μ).val)
    (hI : Integrable (physicalLineLeast μ).val)
    (hMass : (∫ x,(physicalLineLeast μ).val x)≤1)
    (hSelected : ∀ β : ℝ, ∀ hb : 0<β,
      FixedLag (zero_lt_one.trans hΓ).le hb (physicalCircleDepthSup prior (zero_lt_one.trans hΓ) β)) :
    ∃ ν : SpectrumP, NonnegFreq ν ∧ (ν : Measure ℝ) {0}=0 ∧
      (∀ t≥0,(physicalLineLeast μ).val t=coldLaplaceLag ν t) ∧
      wardMass ν≤ENNReal.ofReal (4*Γ^2) ∧
      ∃ u : ℝ→SpectrumP,
        (∀ β : ℝ, ∀ hb : 0<β,
          SpectralLimit β (physicalCircleDepthSup prior (zero_lt_one.trans hΓ) β) (u β) ∧
          WeakInProb (fun n : ℕ=>bondLaw (n+1))
            (fun n=>bondSpectrum (Nat.succ_pos n) Γ β) (u β) ∧
          WeakInProb (fun n : ℕ=>disorder (n+1))
            (fun n=>orderedSpectrum (Nat.succ_pos n) Γ β) (u β) ∧
          Tendsto (fun n : ℕ=>meanSpectrum (Nat.succ_pos n) Γ hb) atTop (𝓝 (u β))) ∧
        Tendsto u atTop (𝓝 ν) := by
  have hFix := physicalLineLeast_fixed prior (zero_lt_one.trans hΓ)
  have hCold := (original_one_site_cold_of_spectral_picard prior hΓ hSpec hI hMass).2.1
  exact original_selected_from_cold_lag prior hΓ hSpec (cold_canonical_unit_value hFix) hCold hSelected

end SK
end

#print axioms SK.cold_canonical_unit_value
#print axioms SK.cold_canonical_spectral_witness
#print axioms SK.original_selected_from_cold_lag
#print axioms SK.original_selected_r102_to_cold
