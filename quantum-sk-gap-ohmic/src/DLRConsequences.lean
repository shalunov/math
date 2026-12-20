module
public import DLRImpurity


/-! Witness -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset

def proofGridP : Grid where
  edges n := 2*(n*(n+1))
  root n := ⟨n*(n+1),by omega⟩
  step n := ((n:ℝ)+1)⁻¹
  pos n := by positivity
  fine := (tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
    (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  left := by
    change Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹ * ((n*(n+1):ℕ):ℝ)) atTop atTop
    apply (tendsto_natCast_atTop_atTop (R:=ℝ)).congr
    intro n;push_cast;field_simp
  right := by
    apply (tendsto_natCast_atTop_atTop (R:=ℝ)).congr
    intro n
    change (n:ℝ) = ((n:ℝ)+1)⁻¹ * (↑(2*(n*(n+1)) : ℕ) - ↑(n*(n+1) : ℕ))
    push_cast
    field_simp
    ring

variable {Γ h : ℝ} {K G : ℝ → ℝ}
theorem localFromDLR (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (kg : (∫ t, K t) < Γ) (s : Spectral G) (p : TelegraphP Γ h K G) :
    LocalInput proofGridP Γ h K G :=
  physicalLocal proofGridP a sk hi kg s p

end Marked
end
end

/-! Composed -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {Γ α : ℝ}
  {G : H → ℝ → ℝ} {N K : ℝ → ℝ}
variable {σ : H → Measure ℝ} [∀ i, IsFiniteMeasure (σ i)]

theorem physicalBranches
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
    (bias : H → ℝ)
    (b : Measurable bias) (u : ∀ i, TelegraphP Γ (bias i) K (G i)) :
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
      Tendsto (fun t => t^2 * line μ t) atTop (𝓝 (B/Real.pi))) :=
  openBranches I c j hc hj hn hk hα a mean gi sk ki ha kg rem complexAxis proofGridP bias b
    (fun i => physicalOpen proofGridP ha sk ki kg (u i))

theorem physicalCoefficient
    {ι : Type} (I : Finset ι) (c : ι → ℝ) (j : ι → ℕ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hj : ∀ i ∈ I, 2 ≤ j i)
    (hn : ∀ t, N t = ∑ i ∈ I, c i * line μ t ^ j i)
    (hk : ∀ t, K t = α * line μ t + N t) (hα : 0 ≤ α)
    (a : Inelastic μ)
    (mean : ∀ t, (∫ i, G i t ∂ν) = line μ t)
    (gi : ∀ i, Spectral (G i)) (sk : Spectral K) (ki : Integrable K)
    (ha : 0 < Γ) (kg : (∫ t, K t) < Γ)
    (rem : Removal G K σ)
    (bias : H → ℝ)
    (b : Measurable bias) (u : ∀ i, TelegraphP Γ (bias i) K (G i))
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
    Tendsto (fun s => loss μ s/s) (𝓝[>] 0) (𝓝 B) :=
  openCoefficient I c j hc hj hn hk hα a mean gi sk ki ha kg rem proofGridP bias b
    (fun i => physicalOpen proofGridP ha sk ki kg (u i)) r

theorem physicalTransfer {Γ : ℝ} {K : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {σ : ℝ → Measure ℝ} [∀ i, IsFiniteMeasure (σ i)]
    (ha : 0 < Γ) (sk : Spectral K) (ki : Integrable K) (kg : (∫ t, K t) < Γ)
    (sg : ∀ h, Spectral (G h)) (rem : Removal G K σ)
    (u : ∀ h, TelegraphP Γ h K (G h)) :
    (∀ h s, mc (proper (σ h)) s = stieltjes (σ h) s) ∧
    (∀ h, dm (G h) = proper (σ h) + proper (σ h) ∗ (dm K ∗ dm (G h))) ∧
    (∀ γ p : ℝ, 1 ≤ γ → 0 < p → p < 2*γ-1 → Decay K γ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h, cost (fun t => 1+|t|^p) (proper (σ h)) C) ∧
    CappedTransfer K (fun h => proper (σ h)) Γ :=
  openTransfer ha sk ki kg sg rem proofGridP (fun h => physicalOpen proofGridP ha sk ki kg (u h))


end Marked
end
end


#check Marked.localFromDLR
#print axioms Marked.localFromDLR
#check Marked.physicalBranches
#print axioms Marked.physicalBranches
#check Marked.physicalCoefficient
#print axioms Marked.physicalCoefficient
#check Marked.physicalTransfer
#print axioms Marked.physicalTransfer
