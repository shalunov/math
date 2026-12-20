module
public import SKColdFreeMeshLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

def freeMeshRaw (g : Grid) (m : ℕ) (T : ℝ) (K : ℝ → ℝ)
    (a : Spins (g.edges m)) : ℝ :=
  actP (g.step m) K (site g m) (fun _ => 0) (maskP T (site g m) a)

theorem freeMeshRaw_eq (g : Grid) (m : ℕ) (T : ℝ) (K : ℝ → ℝ) (y : PathP) :
    freeMeshAction g m T K y=freeMeshRaw g m T K (sampleP (site g m) y) := by
  have hs (i : SiteAt g m) :
      signP y (site g m i)=spin (sampleP (site g m) y) i := rfl
  unfold freeMeshAction freeMeshRaw actP quadP
  simp only [mul_zero,Finset.sum_const_zero,zero_add]
  have h (i : SiteAt g m) :
      meshFn T (fun u => g.step m * ∑ j : SiteAt g m, meshFn T (internalP K y u) (site g m j))
        (site g m i) =
      g.step m * ∑ j : SiteAt g m,
        maskP T (site g m) (sampleP (site g m) y) i *
        K (site g m i-site g m j) *
        maskP T (site g m) (sampleP (site g m) y) j := by
    by_cases hi : |site g m i|≤T
    · simp only [meshFn,if_pos hi,maskP]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : |site g m j|≤T
      · simp [internalP,hj,hs]
      · simp [hj]
    · simp [meshFn,maskP,hi]
  simp_rw [h,←Finset.mul_sum]
  ring

def freeMeshPathWeight (g : Grid) (m : ℕ) (T Γ : ℝ) (K : ℝ → ℝ)
    (a : Spins (g.edges m)) : ℝ :=
  freeP (rho Γ (g.step m)) a * Real.exp (freeMeshRaw g m T K a)

/-- The actual finite sampled free window has the original free Markov
transition product times the literal clipped bath weight. There are no
surrogate independent paths or hidden endpoint pins. -/
theorem freeMesh_exact_prior {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (g : Grid) (m : ℕ) (T : ℝ) (K : ℝ → ℝ)
    (f : Spins (g.edges m) → ℝ) :
    ratioP μ (freeMeshWeight g m T K) (fun y => f (sampleP (site g m) y)) =
      (∑ a : Spins (g.edges m), freeMeshPathWeight g m T Γ K a * f a) /
      (∑ a : Spins (g.edges m), freeMeshPathWeight g m T Γ K a) := by
  have hprior := priorTest prior (g.pos m) (sites g m)
  unfold ratioP freeMeshWeight
  simp_rw [freeMeshRaw_eq]
  rw [hprior (fun a => Real.exp (freeMeshRaw g m T K a) * f a),
    hprior (fun a => Real.exp (freeMeshRaw g m T K a)),
    mul_div_mul_left _ _ (by norm_num : (1:ℝ)/2≠0)]
  simp only [freeMeshPathWeight,mul_assoc]

def freeMeshPair (g : Grid) (m : ℕ) (T Γ : ℝ) (K : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (∑ a : Spins (g.edges m), freeMeshPathWeight g m T Γ K a *
    (spin a (sampleIndex g m s)*spin a (sampleIndex g m t))) /
    (∑ a : Spins (g.edges m), freeMeshPathWeight g m T Γ K a)

/-- The literal normalized finite Markov/Gibbs two-point functions have the
original free-window continuum limit in the actual fixed physical time. -/
theorem freeMeshPair_limit {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (g : Grid) (T s t : ℝ) {K : ℝ → ℝ}
    (sk : Spectral K) (hi : Integrable K) :
    Tendsto (fun m => freeMeshPair g m T Γ K s t) atTop
      (𝓝 (freeResponse μ T K (fun y => signP y s*signP y t))) := by
  apply (physical_free_mesh_limit prior g T s t sk hi).congr
  intro m
  exact freeMesh_exact_prior prior g m T K
    (fun a => spin a (sampleIndex g m s)*spin a (sampleIndex g m t))

end SKCold
end

#print axioms SKCold.freeMeshRaw_eq
#print axioms SKCold.freeMesh_exact_prior

#print axioms SKCold.freeMeshPair_limit
