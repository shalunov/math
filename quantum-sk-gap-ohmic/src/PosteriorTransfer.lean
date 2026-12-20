module
public import PosteriorLine


/-! BiasRead -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {H : Type} [MeasurableSpace H] {Γ : ℝ} {K : ℝ → ℝ} {G : H → ℝ → ℝ}
  {g : Grid} {bias : H → ℝ}

theorem spinMeas (g : Grid) (Γ : ℝ) (K : ℝ → ℝ) (b : Measurable bias) (l : ℕ)
    (i j : SiteAt g l) : Measurable (fun x => densityX (finiteSpin g Γ (bias x) K) l i j) := by
  unfold densityX finiteSpin spinMatrix gram
  simp only [of_apply]
  unfold centered gibbs Transfer.weight
  fun_prop

theorem cellMeas (g : Grid) (Γ : ℝ) (K : ℝ → ℝ) (b : Measurable bias) (l : ℕ) :
    Measurable (fun x : H × ℝ =>
      (cellsX (finiteSpin g Γ (bias x.1) K) l (g.root l) 0 x.2).re) := by
  apply Complex.continuous_re.measurable.comp
  unfold cellsX
  apply Finset.measurable_fun_sum
  intro j _
  let I := binX g l (g.root l) j
  let f := fun x : H × ℝ =>
    (densityX (finiteSpin g Γ (bias x.1) K) l (g.root l) j:ℂ) * phase 0 (lagX g l (g.root l) j)
  have v : Measurable f := (Complex.continuous_ofReal.measurable.comp
    ((spinMeas g Γ K b l (g.root l) j).comp (show Measurable (Prod.fst : H × ℝ → H) from measurable_fst))).mul_const
      (phase 0 (lagX g l (g.root l) j))
  have e : (fun x : H × ℝ => tileX (finiteSpin g Γ (bias x.1) K) l (g.root l) j 0 x.2) =
      (Prod.snd ⁻¹' I).indicator f := by
    funext x
    by_cases u : x.2 ∈ binX g l (g.root l) j <;> simp [tileX,I,u,f]
  rw [e]
  exact v.indicator (measurableSet_Ico.preimage measurable_snd)

theorem readBias (b : Measurable bias)
    (lag : ∀ i, LagLaw (finiteSpin g Γ (bias i) K) (G i)) :
    Measurable (Function.uncurry G) := by
  apply measurable_of_tendsto_metrizable (cellMeas g Γ K b)
  apply tendsto_pi_nhds.mpr
  intro x
  have z : ∀ᶠ m in atTop, |site g m (g.root m)| ≤ 0 := by simp [siteRoot]
  simpa [Function.comp_def,Function.uncurry,toneX,phase] using
    (Complex.continuous_re.tendsto _).comp (localView _ (lag x.1) z 0 x.2)

end Marked
end
end

/-! OpenImpurity -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

/-- The bounded-lag open-volume input invoked in RC2, largest-bridge include 79–85.
The left and right cutoffs are physical distances. -/
def openImpurity (g : Grid) (Γ h : ℝ) (K G : ℝ → ℝ) :=
  ∀ R ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ᶠ n in atTop,
    ∀ i j : SiteAt g n, |lagX g n i j| ≤ R →
      D ≤ g.step n * i.val → D ≤ g.step n * ((g.edges n:ℝ)-i.val) →
      D ≤ g.step n * j.val → D ≤ g.step n * ((g.edges n:ℝ)-j.val) →
      |densityX (finiteSpin g Γ h K) n i j - G (lagX g n i j)| ≤ ε

variable {g : Grid} {Γ h : ℝ} {K G : ℝ → ℝ}

theorem recedingLaw (u : openImpurity g Γ h K G) (p : Spectral G) :
    LagLaw (finiteSpin g Γ h K) G := by
  intro i j t y z l
  have q : Tendsto (fun n => densityX (finiteSpin g Γ h K) n (i n) (j n) -
      G (lagX g n (i n) (j n))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε e => ?_
    obtain ⟨D,w⟩ := u (|t|+1) (ε/2) (by positivity)
    filter_upwards [w,l.abs.eventually (gt_mem_nhds (lt_add_one |t|)),
      y.1.eventually (eventually_ge_atTop D),y.2.eventually (eventually_ge_atTop D),
      z.1.eventually (eventually_ge_atTop D),z.2.eventually (eventually_ge_atTop D)]
      with n a b c d f k
    rw [Real.dist_eq,sub_zero]
    exact (a _ _ b.le c d f k).trans_lt (by linarith)
  simpa [Function.comp_def] using q.add (((specContinuous p).tendsto _).comp l)

theorem localFromOpen (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (kg : (∫ t, K t) < Γ) (p : Spectral G) (u : openImpurity g Γ h K G) :
    LocalInput g Γ h K G :=
  fromLag g a sk hi kg h p (recedingLaw u p)

end Marked
end
end

/-! Composition -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {Γ α : ℝ}
  {G : H → ℝ → ℝ} {N K : ℝ → ℝ}
variable {σ : H → Measure ℝ} [∀ i, IsFiniteMeasure (σ i)]

theorem openBranches
    {F : ℂ → H → ℂ} {ι : Type} (I : Finset ι) (c : ι → ℝ) (j : ι → ℕ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hj : ∀ i ∈ I, 2 ≤ j i)
    (hn : ∀ t, N t = ∑ i ∈ I, c i * line μ t ^ j i)
    (hk : ∀ t, K t = α * line μ t + N t) (hα : 0 ≤ α)
    (a : Inelastic μ)
    (mean : ∀ t, (∫ i, G i t ∂ν) = line μ t)
    (gi : ∀ i, Spectral (G i)) (sk : Spectral K) (ki : Integrable K)
    (ha : 0 < Γ) (kg : (∫ t, K t) < Γ)
    (rem : Removal G K σ)
    (complexAxis : 0 < α → Channel μ α ν F)
    (g : Grid) (bias : H → ℝ)
    (b : Measurable bias) (u : ∀ i, openImpurity g Γ (bias i) K (G i)) :
    loading ν (susc G) α ≤ 1 ∧ μ {0} = 0 ∧
    (loading ν (susc G) α < 1 → Gap μ ∧ ExpMoment μ) ∧
    (0 < α →
      (∀ z : ℂ, 0 < z.im → (∫ t, ‖F z t‖^2 ∂ν) ≤ 1/α ∧ ‖Passive.response μ z‖ ≤ 1/Real.sqrt α) ∧
      μ ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α)) • (volume : Measure ℝ) ∧
      μ ≪ volume ∧ volume.withDensity (μ.rnDeriv volume) = μ ∧
      (∀ᵐ w ∂volume, μ.rnDeriv volume w ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α))) ∧
      ∀ w : ℝ, μ {w} = 0) ∧
    (loading ν (susc G) α = 1 →
      let B := Passive.coefficient ν (susc G) (fun i => slope (proper (σ i))) (half (dm N)) α
      0 < B ∧
      Tendsto (fun s => loss μ s/s) (𝓝[>] 0) (𝓝 B) ∧
      Tendsto (fun s => μ.real (Ioc 0 s) / s^2) (𝓝[>] 0) (𝓝 (B/(2*Real.pi))) ∧
      Tendsto (fun t => t^2 * line μ t) atTop (𝓝 (B/Real.pi))) := by
  have joint := readBias b (fun i => recedingLaw (u i) (gi i))
  exact gibbs_branches I c j hc hj hn hk hα a joint mean gi sk ki ha kg rem complexAxis g bias
    (fun i => localFromOpen ha sk ki kg (gi i) (u i))
    (fun i => markedBound ha sk ki kg g (bias i))

theorem openCoefficient
    {ι : Type} (I : Finset ι) (c : ι → ℝ) (j : ι → ℕ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hj : ∀ i ∈ I, 2 ≤ j i)
    (hn : ∀ t, N t = ∑ i ∈ I, c i * line μ t ^ j i)
    (hk : ∀ t, K t = α * line μ t + N t) (hα : 0 ≤ α)
    (a : Inelastic μ)
    (mean : ∀ t, (∫ i, G i t ∂ν) = line μ t)
    (gi : ∀ i, Spectral (G i)) (sk : Spectral K) (ki : Integrable K)
    (ha : 0 < Γ) (kg : (∫ t, K t) < Γ)
    (rem : Removal G K σ)
    (g : Grid) (bias : H → ℝ)
    (b : Measurable bias) (u : ∀ i, openImpurity g Γ (bias i) K (G i))
    (r : loading ν (susc G) α = 1) :
    let A := fun i => slope (proper (σ i))
    let N₂ := half (dm N)
    let B := Passive.coefficient ν (susc G) A N₂ α
    UniformMoment (fun i => proper (σ i)) 2 ∧
    UniformMoment (fun i => proper (σ i)) (5/2) ∧
    (∀ i, 0 < susc G i →
      0 < A i ∧
      Tendsto (fun s => ((stieltjes (σ i) s)⁻¹ - (stieltjes (σ i) 0)⁻¹)/s^2)
        (𝓝[>] 0) (𝓝 (A i)) ∧
      A i = (∫ t, t^2 ∂proper (σ i))/(2*(stieltjes (σ i) 0)^2)) ∧
    Integrable (fun t => t^2*N t) ∧ N₂ = (∫ t, t^2*N t)/2 ∧
    Integrable (fun i => susc G i ^ 2 * (A i + N₂)) ν ∧
    0 < α^2 * (∫ i, susc G i ^ 3 ∂ν) ∧
    0 < B ∧ B^2 = (∫ i, susc G i ^ 2 * (A i + N₂) ∂ν)/(α^2 * ∫ i, susc G i ^ 3 ∂ν) ∧
    Tendsto (fun s => loss μ s/s) (𝓝[>] 0) (𝓝 B) := by
  have joint := readBias b (fun i => recedingLaw (u i) (gi i))
  exact gibbs_coefficient I c j hc hj hn hk hα a joint mean gi sk ki ha kg rem g bias
    (fun i => localFromOpen ha sk ki kg (gi i) (u i))
    (fun i => markedBound ha sk ki kg g (bias i)) r

theorem openTransfer {Γ : ℝ} {K : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {σ : ℝ → Measure ℝ} [∀ i, IsFiniteMeasure (σ i)]
    (ha : 0 < Γ) (sk : Spectral K) (ki : Integrable K) (kg : (∫ t, K t) < Γ)
    (sg : ∀ h, Spectral (G h)) (rem : Removal G K σ)
    (g : Grid) (u : ∀ h, openImpurity g Γ h K (G h)) :
    (∀ h s, mc (proper (σ h)) s = stieltjes (σ h) s) ∧
    (∀ h, dm (G h) = proper (σ h) + proper (σ h) ∗ (dm K ∗ dm (G h))) ∧
    (∀ γ p : ℝ, 1 ≤ γ → 0 < p → p < 2*γ-1 → Decay K γ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h, cost (fun t => 1+|t|^p) (proper (σ h)) C) ∧
    CappedTransfer K (fun h => proper (σ h)) Γ :=
  all_bias_transfer ha sk ki kg sg rem g
    (fun h => localFromOpen ha sk ki kg (sg h) (u h))
    (markedBound ha sk ki kg g)

end Marked
end
end


#check Marked.spinMeas
#print axioms Marked.spinMeas
#check Marked.cellMeas
#print axioms Marked.cellMeas
#check Marked.readBias
#print axioms Marked.readBias
#check Marked.recedingLaw
#print axioms Marked.recedingLaw
#check Marked.localFromOpen
#print axioms Marked.localFromOpen
#check Marked.openBranches
#print axioms Marked.openBranches
#check Marked.openCoefficient
#print axioms Marked.openCoefficient
#check Marked.openTransfer
#print axioms Marked.openTransfer
