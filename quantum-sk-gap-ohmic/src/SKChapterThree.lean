module
public import SKConditionalFull

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

theorem realized_kernel (hl : GridLimit hg hb μ) :
    ∀ᵐ z ∂(μ : Measure _), let K := limitQ Γ hb z
      let c := profile Γ hb z
      Continuous (Function.uncurry K) ∧
      (∀ t s : Tick β, K t s = readQ z t s) ∧
      (∀ t s v, |K t v-K s v| ≤ 2*Γ*|t-s| ∧ |K v t-K v s| ≤ 2*Γ*|t-s|) ∧
      (∀ t s, K t s = c |t-s|) ∧
      (∀ t ∈ Icc 0 β, K 0 t = c t ∧ c t ∈ Band ∧ c (β-t) = c t) ∧
      c 0 = 1 ∧ HankelPositive β c ∧ ∃! ν, FoldedLaw β c ν := by
  filter_upwards [realization_folded hl] with z hz
  refine ⟨limitQ_cont hg hb z,fun t s => (realized hg hz.1 t s).symm,limitQ_lip hg hb z,
    fun _ _ => rfl,fun t ht => ⟨?_,profile_bound hg hz.1 ht,profile_symm hg hz.1 ht⟩,
    (profile_tick hg hz.1 (origin hb)).trans (hz.1.diag _),hz.2⟩
  simp [limitQ,abs_of_nonneg ht.1]

/-- R102, thm:microscopic-stationarity, original ordered Gaussian SK convention. -/
theorem microscopic_stationarity_folded (hg : 0 ≤ Γ) (hb : 0 < β) :
    (∀ N : ℕ → ℕ, Tendsto N atTop atTop →
      ∃ ρ : ProbabilityMeasure (GridSpace β), GridLimit hg hb ρ ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => gridLaw hg hb (N (φ k))) atTop (𝓝 ρ)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun m => limsup (fun n => ∫ g : Sample n,
        (∫ p, ({p : History n | ε < gridNorm β m p}).indicator (fun _ => (1:ℝ)) p
          ∂gibbsLoops (energy g) Γ β) ∂disorder n) atTop) atTop (𝓝 0)) ∧
    ∀ ρ : ProbabilityMeasure (GridSpace β), GridLimit hg hb ρ →
      ∀ᵐ z ∂(ρ : Measure _), let K := limitQ Γ hb z
        let c := profile Γ hb z
        Continuous (Function.uncurry K) ∧
        (∀ t s : Tick β, K t s = readQ z t s) ∧
        (∀ t s v, |K t v-K s v| ≤ 2*Γ*|t-s| ∧ |K v t-K v s| ≤ 2*Γ*|t-s|) ∧
        (∀ t s, K t s = c |t-s|) ∧
        (∀ t ∈ Icc 0 β, K 0 t = c t ∧ c t ∈ Band ∧ c (β-t) = c t) ∧
        c 0 = 1 ∧ HankelPositive β c ∧ ∃! ν, FoldedLaw β c ν :=
  ⟨grid_compact hg hb,fun _ he => grid_tightness hg hb he,fun _ => realized_kernel⟩

-- REPORTS
end SK
end
end
#check SK.realized_kernel
#print axioms SK.realized_kernel
#check SK.microscopic_stationarity_folded
#print axioms SK.microscopic_stationarity_folded
