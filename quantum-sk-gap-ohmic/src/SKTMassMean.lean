module
public import SKTZoomMoments

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem response_point (a : lightLog μ f) (h : 0 ≤ d) :
    ∃ t ∈ Set.Icc (0:ℝ) d, 2*massResponse μ f d = deriv (deriv (cgf f μ)) t := by
  have b (r) := (analyticAt_cgf (light_interior a r))
  rcases h.eq_or_lt with h|h
  · subst d
    refine ⟨0,⟨le_rfl,le_rfl⟩,?_⟩
    have y := iteratedDeriv_two_cgf (light_interior a 0)
    rw [iteratedDeriv_succ,iteratedDeriv_one,deriv_cgf_zero (light_interior a 0)] at y
    simp only [y,massResponse,if_true,zero_mul,Real.exp_zero,mul_one,mgf,integral_const,
      probReal_univ,one_smul,div_one]
    ring
  let g := fun x => x*deriv (cgf f μ) x - cgf f μ x
  have i (x : ℝ) : HasDerivAt g (x*deriv (deriv (cgf f μ)) x) x := by
    simpa [g] using! (((hasDerivAt_id' x).fun_mul (b x).deriv.differentiableAt.hasDerivAt).sub
      (b x).differentiableAt.hasDerivAt)
  have j (x : ℝ) : HasDerivAt (fun y => y^2) (2*x) x := by simpa using! (hasDerivAt_id' x).pow 2
  obtain ⟨r,v,w⟩ := exists_ratio_deriv_eq_ratio_slope g h
    (fun x _ => (i x).continuousAt.continuousWithinAt)
    (fun x _ => (i x).hasDerivWithinAt.differentiableWithinAt) (fun y => y^2) (by fun_prop)
    (fun x _ => (j x).hasDerivWithinAt.differentiableWithinAt)
  rw [(i r).deriv,(j r).deriv,show g 0 = 0 by simp [g,cgf,mgf],
    show g d = d^2*massResponse μ f d by
      unfold g
      rw [moment_first a,moment_product μ f]
      dsimp only
      rw [(moment_derivative a d).deriv]
      ring] at w
  refine ⟨r,⟨v.1.le,v.2.le⟩,?_⟩
  apply mul_left_cancel₀ (show d^2*r ≠ 0 from (mul_pos (sq_pos_of_pos h) v.1).ne')
  linarith

-- REPORTS
end SK
end
end
#check SK.response_point
#print axioms SK.response_point
