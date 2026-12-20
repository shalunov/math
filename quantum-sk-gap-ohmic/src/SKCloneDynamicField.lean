module
public import SKClonePositiveClockFactor

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

variable {n m : ℕ} {R I : Type} [Fintype R] [Fintype I]

def cloneDynamicFiniteKernel (u : I→ClockVector) (A : Kern) : Kern :=
  ∑ i,∑ j,cloneDynamicClockMatrix u A i j • clockRank (u i) (u j)

def cloneProjectedLeg (β : ℝ) (u : I→ClockVector) (B : Matrix I I ℝ)
    (p : History n) (i : Fin n) (c : I) : ℝ :=
  ∑ j,B c j*(∫ t,oneLeg β p i (u j) t ∂clock)

/-- The finite dynamic diagonal field is realized independently
    per site and clone and per final leaf class, using real
    coefficients of the physical residual clock. -/
def cloneDynamicField (β : ℝ) (u : I→ClockVector) (B : Matrix I I ℝ)
    (c : LeafCode m) (k : ℕ)
    (j : R × (Finset (Fin m) × (Fin n × I))) (x : (R→History n)×Fin m) :=
  if leafCut c x.2 (k+1)=j.2.1 then β*cloneProjectedLeg β u B (x.1 j.1) j.2.2.1 j.2.2.2 else 0

theorem clone_projected_leg_dot (β : ℝ) (u : I→ClockVector) (B : Matrix I I ℝ)
    (A : Kern) (hB : ∀ i j,(∑ c,B c i*B c j)=cloneDynamicClockMatrix u A i j)
    (p q : History n) (j : Fin n) :
    (∑ c,cloneProjectedLeg β u B p j c*cloneProjectedLeg β u B q j c) =
      ∑ e,∑ f, cloneDynamicClockMatrix u A e f *
        (∫ t,oneLeg β p j (u e) t ∂clock)*(∫ t,oneLeg β q j (u f) t ∂clock) := by
  unfold cloneProjectedLeg
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _=>?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _=>?_
  simp_rw [← hB e f,Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _=>?_
  ring

theorem clone_projected_group_local_dot (hn : 0<n) (β : ℝ) (u : I→ClockVector)
    (B : Matrix I I ℝ) (A : Kern)
    (hB : ∀ i j,(∑ c,B c i*B c j)=cloneDynamicClockMatrix u A i j) (p q : History n) :
    (∑ j : Fin n×I, (β*cloneProjectedLeg β u B p j.1 j.2)*
      (β*cloneProjectedLeg β u B q j.1 j.2)) =
      (n:ℝ)*β^2*inner ℝ (cloneDynamicFiniteKernel u A) (Rblock β p q) := by
  unfold cloneDynamicFiniteKernel
  simp only [Fintype.sum_prod_type,sum_inner,real_inner_smul_left,cross_rank]
  have hne : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [show ∀ x y : ℝ, (β*x)*(β*y)=β^2*(x*y) from fun _ _=>by ring,
    ← Finset.mul_sum,clone_projected_leg_dot β u B A hB]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Finset.mul_sum]
  field_simp
  simp_rw [mul_assoc,← Finset.mul_sum]

theorem clone_dynamic_field_dot (hn : 0<n) (β : ℝ) (u : I→ClockVector)
    (B : Matrix I I ℝ) (A : Kern)
    (hB : ∀ i j,(∑ c,B c i*B c j)=cloneDynamicClockMatrix u A i j)
    (c : LeafCode m) (k : ℕ) (x y : (R→History n)×Fin m) :
    cloneGaussianCov (cloneDynamicField β u B c k) x y =
      if trialDepth k c x.2 y.2=k+1 then
        (n:ℝ)*β^2*∑ a,inner ℝ (cloneDynamicFiniteKernel u A) (Rblock β (x.1 a) (y.1 a))
      else 0 := by
  have he : leafCut c x.2 (k+1)=leafCut c y.2 (k+1) ↔ trialDepth k c x.2 y.2=k+1 := by
    rw [leaf_eq]
    constructor
    · intro h
      have h₁ := Nat.le_findGreatest (n:=k+1) le_rfl h
      exact le_antisymm (Nat.findGreatest_le _) h₁
    · intro h
      exact Nat.findGreatest_of_ne_zero (P:=sameStart c x.2 y.2) h (by omega)
  rw [← if_congr he rfl rfl]
  unfold cloneGaussianCov cloneDynamicField
  by_cases hs : leafCut c x.2 (k+1)=leafCut c y.2 (k+1)
  · rw [if_pos hs,Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type,hs]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (leafCut c y.2 (k+1))]
    · simp only [if_true]
      simpa only [Fintype.sum_prod_type] using
        (clone_projected_group_local_dot hn β u B A hB (x.1 a) (y.1 a))
    · intro K _ hk
      simp [Ne.symm hk]
    · simp
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hx : leafCut c x.2 (k+1)=j.2.1
    · have hy : leafCut c y.2 (k+1)≠j.2.1 := fun hy=>hs (hx.trans hy.symm)
      simp [hx,hy]
    · simp [hx]

end SK
end
end
#print axioms SK.clone_projected_group_local_dot
#print axioms SK.clone_dynamic_field_dot
