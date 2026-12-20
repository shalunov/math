module
public import SKCloneOriginalConstrainedGaussian
public import SKCloneRetainedLaw
public import SKUniformSample

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK
variable {n ℓ : ℕ} {R : Type} [Fintype R]

def cloneExactGroupWindow (β : ℝ) (D : R×R→Kern) (ε : ℝ) : Set (R→History n) :=
  {x | ∀ ab,‖cloneCrossBlocks β x x ab-D ab‖<ε}

theorem clone_exact_group_window_meas (β : ℝ) (D : R×R→Kern) (ε : ℝ) :
    MeasurableSet (cloneExactGroupWindow (n:=n) β D ε) := by
  have he : cloneExactGroupWindow (n:=n) β D ε =
      ⋂ ab : R×R, {p | ‖Rblock β (p ab.1) (p ab.2)-D ab‖<ε} := by
    ext p
    simp only [cloneExactGroupWindow,Set.mem_ofPred_eq,Set.mem_iInter,cloneCrossBlocks]
  rw [he]
  exact MeasurableSet.iInter fun ab=>measurableSet_lt
    (clone_cross_block_ball_meas β ab.1 ab.2 (D ab)) measurable_const

def cloneFreeGroup (n : ℕ) (R : Type) [Fintype R] (Γ β : ℝ) :
    Measure (R→History n) := Measure.pi fun _ : R=>freeLoops n Γ β

def cloneExactGroupPrior (Γ β : ℝ) (D : R×R→Kern) (ε : ℝ) :
    Measure (cloneExactGroupWindow (n:=n) β D ε) :=
  (cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε))⁻¹ •
    (cloneFreeGroup n R Γ β).comap Subtype.val

theorem clone_exact_group_prior_prob {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (D : R×R→Kern) (ε : ℝ)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    IsProbabilityMeasure (cloneExactGroupPrior (n:=n) Γ β D ε) := by
  have hU : IsProbabilityMeasure (freeLoops n Γ β) := free_prob hΓ hβ n
  have hP : IsProbabilityMeasure (cloneFreeGroup n R Γ β) := by
    unfold cloneFreeGroup
    infer_instance
  constructor
  unfold cloneExactGroupPrior
  rw [Measure.smul_apply,smul_eq_mul,comap_subtype_coe_apply
    (clone_exact_group_window_meas β D ε),Subtype.coe_image_univ,
    ENNReal.inv_mul_cancel hE (measure_ne_top _ _)]

/-- A true finite restricted integral, not a conditional law
    inserted by assumption. This is the same factor for both
    endpoints of original log partition comparison. -/
theorem clone_exact_group_prior_integral (Γ β : ℝ) (D : R×R→Kern) (ε : ℝ)
    (f : (R→History n)→ℝ) :
    (∫ x : cloneExactGroupWindow (n:=n) β D ε, f x.1 ∂cloneExactGroupPrior Γ β D ε) =
      (cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)).toReal⁻¹ *
        ∫ x in cloneExactGroupWindow β D ε,f x ∂cloneFreeGroup n R Γ β := by
  unfold cloneExactGroupPrior
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  congr 1
  have he := MeasurableEmbedding.subtype_coe (clone_exact_group_window_meas (n:=n) β D ε)
  have H := he.integral_map (μ:=(cloneFreeGroup n R Γ β).comap Subtype.val) f
  rw [map_comap_subtype_coe (clone_exact_group_window_meas β D ε)] at H
  exact H.symm

/-- Finite constrained group comparison on the normalized literal
    product of original free loops restricted to the physical
    d×d Hilbert block ball. The test is the same-original-site
    mixed monomial, averaged across the actual volume and held
    fixed throughout interpolation. -/
theorem clone_actual_group_test_upper {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    {I J W : Type} [Fintype I] [Fintype J] [Fintype W] (r : W→R)
    (D₀ : R×R→Kern) (ε θ : ℝ) (hε : 0≤ε)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D₀ ε)≠0)
    (ν : Measure (Fin ℓ)) [IsProbabilityMeasure ν]
    (D : Fin ℓ→Fin ℓ→R×R→Kern) (hD : ∀ j,D j j=D₀)
    (Y : J→Fin ℓ→ℝ) (G : I→(cloneExactGroupWindow (n:=n) β D₀ ε × Fin ℓ)→ℝ)
    (hG : ∀ i,Tame (G i))
    (hComp : ∀ x y, (∑ j,Y j x*Y j y) = (n:ℝ)*cloneGroupXi β (D x y))
    (hSite : ∀ x y, cloneGaussianCov G x y =
      (n:ℝ)*β^2* ∑ ab,inner ℝ (D x.2 y.2 ab) (cloneCrossBlocks β x.1.1 y.1.1 ab)) :
    let μ := (cloneExactGroupPrior (n:=n) Γ β D₀ ε).prod ν
    let b := fun p : cloneExactGroupWindow (n:=n) β D₀ ε × Fin ℓ=>
      (n:ℝ)*θ*clone_original_actual_empirical_moment β r p.1.1
    cloneRawValue μ b (cloneActualGroupLoad β (fun p=>p.1.1) Prod.snd Y) ≤
      cloneRawValue μ b G + (n:ℝ)*β^2*(Fintype.card R:ℝ)^2*ε^2/4 := by
  have hQ := clone_exact_group_prior_prob hΓ hβ D₀ ε hE
  intro μ b
  have hμ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hsp : Measurable (fun p : cloneExactGroupWindow (n:=n) β D₀ ε × Fin ℓ=>p.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  have hB : Tame (fun p : R→History n=>clone_original_actual_empirical_moment β r p) :=
    ⟨clone_empirical_moment_meas β r,1,clone_empirical_moment_cap hn β r⟩
  refine clone_original_constrained_gaussian (μ:=μ) hn β ε hε D (fun p=>p.1.1) Prod.snd Y G b
    hsp (fun j=>pair_tame (finite_tame (Y j)) measurable_snd) hG ?_ (fun x y=>hComp x.2 y.2) hSite ?_
  · exact tame_mul (tame_const ((n:ℝ)*θ)) (pair_tame hB hsp)
  · intro x ab
    rw [hD]
    exact (x.1.property ab).le

end SK
end
end
#print axioms SK.clone_exact_group_prior_integral
#print axioms SK.clone_actual_group_test_upper
