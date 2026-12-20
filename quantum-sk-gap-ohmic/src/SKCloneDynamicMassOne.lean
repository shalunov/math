module
public import SKCloneDynamicField
public import SKRowMoments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

variable {n m : ℕ} {R I : Type} [Fintype R] [Fintype I]

/-- The actual Gaussian mass-one last-layer integration on the finite
    dynamic field, before integrating any physical spin or tester.
    The original restricted or full spin prior can be used on this
    pointwise identity: the terminal dynamical dyad tilt is exactly
    n β²/2 times the sum of actual diagonal-kernel tests. -/
theorem clone_dynamic_mass_one_actual (hn : 0<n) (β : ℝ) (u : I→ClockVector)
    (B : Matrix I I ℝ) (A : Kern)
    (hB : ∀ i j,(∑ c,B c i*B c j)=cloneDynamicClockMatrix u A i j)
    (c : LeafCode m) (k : ℕ) (x : (R→History n)×Fin m) (score : ℝ) :
    let jType := R × (Finset (Fin m) × (Fin n × I))
    (∫ g : jType→ℝ, Real.exp ((∑ j,cloneDynamicField β u B c k j x*g j)+score) ∂white jType) =
      Real.exp ((n:ℝ)*β^2/2*∑ a,inner ℝ (cloneDynamicFiniteKernel u A) (Qblock β (x.1 a)) + score) := by
  intro jType
  rw [white_laplace]
  have h := clone_dynamic_field_dot hn β u B A hB c k x x
  have e : trialDepth k c x.2 x.2 = k+1 :=
    Nat.findGreatest_eq (P:=sameStart c x.2 x.2) (by intro t _;rfl)
  rw [e,if_pos rfl] at h
  simp only [cloneGaussianCov,← sq] at h
  rw [h]
  simp only [Qblock]
  congr 1
  ring

end SK
end
end
#print axioms SK.clone_dynamic_mass_one_actual
