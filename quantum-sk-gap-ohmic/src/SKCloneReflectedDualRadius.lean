module
public import SKReplicaReflectLimitTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {I J : Type*} [Fintype I] [Fintype J]

theorem clone_reflect_quad_scaled (z : ℝ) (b : I→ℝ) (Q : I×I→ℝ) :
    reflectPanelQuad (fun i=>z*b i) Q=z^2*reflectPanelQuad b Q := by
  unfold reflectPanelQuad
  simp_rw [show ∀ i j,z*b i*(z*b j)*Q (i,j)=z^2*(b i*b j*Q (i,j)) by intros;ring]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>(Finset.mul_sum ..).symm)

theorem clone_reflect_quad_raise_diagonal (Q : I×I→ℝ) (hQ : ∀ j,Q (j,j)≤1) (a : I→ℝ) :
    reflectPanelQuad a Q ≤ reflectPanelQuad a (fun j=>if j.1=j.2 then 1 else Q j) := by
  unfold reflectPanelQuad
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro k _
  by_cases h : j=k
  · subst k
    simp only [if_true]
    exact (mul_le_mul_of_nonneg_left (hQ j) (mul_self_nonneg (a j)))
  · simp only [if_neg h,le_rfl]

/-- Delta-free dual direction. Use the coefficients -B*a on all
outside clones simultaneously, where B is the sum of the root
coefficients. Raising their diagonal caps to 1 only loosens the
quadratic bound. No neighborhood recurrence, positive scalar
trial mark or directed overlap representation is needed for this
deterministic Schur step. -/
theorem clone_reflected_dual_radius_floor
    (Q : I×I→ℝ) (C : J×J→ℝ) (r : J→ℝ) (hC : ∀ j,C (j,j)≤1)
    (hGram : ∀ (b : I→ℝ) (c : J→ℝ),0≤reflectPanelQuad b Q +
      2*(∑ i,b i)*(∑ j,c j*r j)+reflectPanelQuad c C)
    (b : I→ℝ) (a : J→ℝ) :
    (∑ i,b i)^2*(2*(∑ j,a j*r j)-
      reflectPanelQuad a (fun j=>if j.1=j.2 then 1 else C j)) ≤ reflectPanelQuad b Q := by
  let s := ∑ i,b i
  let c : J→ℝ := fun j=> -s*a j
  have hc : (∑ j,c j*r j) = -s*(∑ j,a j*r j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _=>by dsimp only [c];ring)
  have e := hGram b c
  change 0≤reflectPanelQuad b Q+2*s*(∑ j,c j*r j)+reflectPanelQuad c C at e
  rw [hc,show reflectPanelQuad c C=(-s)^2*reflectPanelQuad a C from clone_reflect_quad_scaled _ _ _,
    neg_sq] at e
  have h := mul_le_mul_of_nonneg_left (clone_reflect_quad_raise_diagonal C hC a) (sq_nonneg s)
  change s^2*(2*(∑ j,a j*r j)-
    reflectPanelQuad a (fun j=>if j.1=j.2 then 1 else C j))≤reflectPanelQuad b Q
  nlinarith only [h,e]

end SK
end
end
#print axioms SK.clone_reflect_quad_raise_diagonal
#print axioms SK.clone_reflected_dual_radius_floor
