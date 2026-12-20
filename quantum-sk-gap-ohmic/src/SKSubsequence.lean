module
public import SKRandomFold

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}

def meanProfile (Γ : ℝ) (hb : 0 < β) (μ : ProbabilityMeasure (GridSpace β)) (t : ℝ) :=
  ∫ z, profile Γ hb z t ∂(μ : Measure _)

theorem along_grid (hN : Tendsto N atTop atTop)
    (l : Tendsto (fun k => gridLaw hg hb (N k)) atTop (𝓝 μ))
    (ht : t ∈ Icc 0 β) {F : ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun k => ∫ g : Sample (N k), (∫ p, F (Q p 0 t)
      ∂gibbsLoops (energy g) Γ β) ∂disorder (N k)) atTop
        (𝓝 (∫ z, F (profile Γ hb z t) ∂(μ : Measure _))) := by
  have h := joint_tests (fun _ : Unit => 0) (fun _ => t) hN l (fun _ => ⟨le_rfl,hb.le⟩)
    (fun _ => ht) (hF.comp (continuous_apply ()))
  simpa only [Function.comp_def,limitQ,zero_sub,abs_neg,abs_of_nonneg ht.1] using h

theorem realized_mixture (hl : GridLimit hg hb μ) :
    ∃ (f : GridSpace β → SpectrumP) (hf : Measurable (fun z => (f z : Measure ℝ))),
      (∀ᵐ z ∂(μ : Measure _), FoldedLaw β (profile Γ hb z) (f z : Measure ℝ)) ∧
      SpectralLimit β (meanProfile Γ hb μ) (mixture (μ : Measure _) f hf.aemeasurable) := by
  obtain ⟨f,hf,a⟩ := measurable_random_law hl
  have hs : ∀ᵐ z ∂(μ : Measure _), NonnegFreq (f z) := a.mono fun _ hz => hz.support
  have w : FoldedLaw β (meanProfile Γ hb μ)
      (mixture (μ : Measure _) f hf.aemeasurable : Measure ℝ) := by
    refine ⟨inferInstance,mixture_support _ hs,fun t ht => ?_⟩
    exact (integral_congr_ae (a.mono fun _ hz => hz.value t ht)).trans
      (mixture_lag hb ht hf.aemeasurable hs).symm
  exact ⟨f,hf,a,w,fun _ h => folding_unique hb h w⟩

theorem mean_along_grid (hN : Tendsto N atTop atTop) (pos : ∀ k, 0 < N k)
    (l : Tendsto (fun k => gridLaw hg hb (N k)) atTop (𝓝 μ))
    (h : FoldedLaw β (meanProfile Γ hb μ) (ν : Measure ℝ)) :
    Tendsto (fun k => meanSpectrum (pos k) Γ hb) atTop (𝓝 ν) := by
  apply all_lag_limit hb (fun k => mean_support (pos k) Γ hb) h.support
  intro t ht
  have p := Ioo_subset_Icc_self ht
  simp_rw [mean_lag (pos _) hg hb p]
  change Tendsto _ _ (𝓝 (∫ x, thermal β t x ∂(ν : Measure ℝ)))
  rw [← h.value t p]
  exact along_grid hN l p continuous_id

theorem physical_subsequence (hg : 0 ≤ Γ) (hb : 0 < β)
    (hN : Tendsto N atTop atTop) (pos : ∀ k, 0 < N k) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (GridSpace β)) (f : GridSpace β → SpectrumP)
      (hf : Measurable (fun z => (f z : Measure ℝ))),
      StrictMono φ ∧ Tendsto (fun k => gridLaw hg hb (N (φ k))) atTop (𝓝 μ) ∧
      (∀ᵐ z ∂(μ : Measure _), FoldedLaw β (profile Γ hb z) (f z : Measure ℝ)) ∧
      SpectralLimit β (meanProfile Γ hb μ) (mixture (μ : Measure _) f hf.aemeasurable) ∧
      Tendsto (fun k => meanSpectrum (pos (φ k)) Γ hb) atTop
        (𝓝 (mixture (μ : Measure _) f hf.aemeasurable)) := by
  obtain ⟨ν,h,φ,p,l⟩ := grid_compact hg hb N hN
  obtain ⟨f,hf,a,b⟩ := realized_mixture h
  exact ⟨φ,ν,f,hf,p,l,a,b,mean_along_grid (hN.comp p.tendsto_atTop) (fun k => pos (φ k)) l b.1⟩

theorem grid_exhaustion {X : Type} [TopologicalSpace X] {u : ℕ → X} {x : X}
    (hg : 0 ≤ Γ) (hb : 0 < β) (hN : Tendsto N atTop atTop)
    (h : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ μ : ProbabilityMeasure (GridSpace β),
      Tendsto (fun k => gridLaw hg hb (N (φ k))) atTop (𝓝 μ) →
      Tendsto (fun k => u (φ k)) atTop (𝓝 x)) :
    Tendsto u atTop (𝓝 x) := by
  by_contra e
  obtain ⟨s,hs,hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp e
  obtain ⟨ψ,m,q⟩ := extraction_of_frequently_atTop hf
  obtain ⟨ρ,_,φ,p,l⟩ := grid_compact hg hb (N ∘ ψ) (hN.comp m.tendsto_atTop)
  obtain ⟨k,hk⟩ := ((h (ψ ∘ φ) (m.comp p) ρ l).eventually (eventually_mem_set.mpr hs)).exists
  exact q (φ k) hk

-- REPORTS
end SK
end
end
#check SK.along_grid
#print axioms SK.along_grid
#check SK.realized_mixture
#print axioms SK.realized_mixture
#check SK.mean_along_grid
#print axioms SK.mean_along_grid
#check SK.physical_subsequence
#print axioms SK.physical_subsequence
#check SK.grid_exhaustion
#print axioms SK.grid_exhaustion
