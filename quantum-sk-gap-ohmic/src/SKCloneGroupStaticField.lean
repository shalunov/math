module
public import SKCloneGroupTreeCompensation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

variable {n m : ℕ} {R I J : Type} [Fintype R] [Fintype I] [Fintype J]

def cloneCommonField (β : ℝ) (Z : I→Fin m→ℝ)
    (e : Fin n×I) (x : (R→History n)×Fin m) : ℝ :=
  ∑ a,siteTree β Z e (x.1 a,x.2)

def cloneOwnField (β : ℝ) (Z : J→Fin m→ℝ)
    (e : R×(Fin n×J)) (x : (R→History n)×Fin m) : ℝ :=
  siteTree β Z e.2 (x.1 e.1,x.2)

def cloneStaticField (β : ℝ) (Z : I→Fin m→ℝ) (W : J→Fin m→ℝ) :
    (Fin n×I) ⊕ (R×(Fin n×J)) → ((R→History n)×Fin m)→ℝ :=
  Sum.elim (cloneCommonField β Z) (cloneOwnField β W)

theorem clone_common_field_dot (hn : 0<n) (β : ℝ) (Z : I→Fin m→ℝ)
    (x y : (R→History n)×Fin m) :
    cloneGaussianCov (cloneCommonField β Z) x y =
      (n:ℝ)*rowDot Z x.2 y.2 * ∑ ab : R×R,staticCoord β (x.1 ab.1,y.1 ab.2) := by
  unfold cloneGaussianCov cloneCommonField
  calc
    _ = ∑ a : R,∑ b : R,rowDot (siteTree β Z) (x.1 a,x.2) (y.1 b,y.2) := by
      simp only [rowDot,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _=>Finset.sum_comm
    _ = _ := by
      simp_rw [field_dot hn]
      rw [Finset.mul_sum,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

theorem clone_own_field_dot (hn : 0<n) (β : ℝ) (Z : J→Fin m→ℝ)
    (x y : (R→History n)×Fin m) :
    cloneGaussianCov (cloneOwnField β Z) x y =
      (n:ℝ)*rowDot Z x.2 y.2 * ∑ a : R,staticCoord β (x.1 a,y.1 a) := by
  unfold cloneGaussianCov cloneOwnField
  rw [Fintype.sum_prod_type,mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change rowDot (siteTree β Z) (x.1 a,x.2) (y.1 a,y.2)=_
  rw [field_dot hn]
  ring

/-- Actual path realization of the two static marked clone
    fields: a common ancestor covariance u and a separate
    per-clone covariance v. The field coupling uses precisely
    the original temporal means of the actual replicas. -/
theorem clone_static_field_dot (hn : 0<n) {β : ℝ} (hβ : 0<β)
    (Z : I→Fin m→ℝ) (W : J→Fin m→ℝ) (x y : (R→History n)×Fin m)
    (u v : ℝ) (hZ : rowDot Z x.2 y.2=β^2*u) (hW : rowDot W x.2 y.2=β^2*v) :
    cloneGaussianCov (cloneStaticField β Z W) x y =
      (n:ℝ)*β^2*∑ ab,inner ℝ
        ((u+(if ab.1=ab.2 then v else 0)) • probeMark hβ 0)
        (cloneCrossBlocks β x.1 y.1 ab) := by
  have e : cloneGaussianCov (cloneStaticField β Z W) x y =
      cloneGaussianCov (cloneCommonField β Z) x y + cloneGaussianCov (cloneOwnField β W) x y := by
    simp only [cloneGaussianCov,cloneStaticField,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [e,clone_common_field_dot hn,clone_own_field_dot hn,hZ,hW]
  simp only [real_inner_smul_left,cloneCrossBlocks,static_project,add_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have he : (∑ ab : R×R, (if ab.1=ab.2 then v else 0) *
      staticCoord β (x.1 ab.1,y.1 ab.2)) = v * ∑ a,staticCoord β (x.1 a,y.1 a) := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _=>?_ 
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ h
      simp [Ne.symm h]
    · simp
  rw [he]
  ring

theorem clone_common_profile_mono (β s : ℝ) {t : ℕ→ℝ} (hm : Monotone t) :
    Monotone (fun j=>β^2*min s (t j)) :=
  fun _ _ h=>mul_le_mul_of_nonneg_left (min_le_min_left _ (hm h)) (sq_nonneg _)

theorem clone_own_profile_mono (β s : ℝ) {t : ℕ→ℝ} (hm : Monotone t) :
    Monotone (fun j=>β^2*(t j-min s (t j))) := by
  intro i j h
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have eq (t : ℝ) : t-min s t=max 0 (t-s) := by
    rcases le_total s t with he|he
    · rw [min_eq_left he,max_eq_right (sub_nonneg.mpr he)]
    · rw [min_eq_right he,max_eq_left (sub_nonpos.mpr he),sub_self]
  rw [eq,eq]
  exact max_le_max_left _ (sub_le_sub_right (hm h) _)

/-- Exact finite marked grouped Gaussian realization of the two
    scalar field components up to the true dynamic endpoint.
    Times may be held constant after T so that the equal-leaf
    final layer later adds only the residual operator field. -/
theorem clone_original_static_fields_realized (hn : 0<n) {β s : ℝ} (hβ : 0<β) (hs : 0≤s)
    (k : ℕ) (c : LeafCode m) (t : ℕ→ℝ) (ht : t 0=0) (hm : Monotone t)
    (x y : (R→History n)×Fin m) :
    let Z := trialLoad k c (fun j=>β^2*min s (t j))
    let W := trialLoad k c (fun j=>β^2*(t j-min s (t j)))
    let u := t (trialDepth k c x.2 y.2)
    cloneGaussianCov (cloneStaticField β Z W) x y =
      (n:ℝ)*β^2*∑ ab,inner ℝ
        ((if ab.1=ab.2 then u else min s u) • probeMark hβ 0)
        (cloneCrossBlocks β x.1 y.1 ab) := by
  intro Z W u
  have hZ : rowDot Z x.2 y.2=β^2*min s u :=
    leaf_cov k c _ (by simp [ht,min_eq_right hs]) (clone_common_profile_mono β s hm) x.2 y.2
  have hW : rowDot W x.2 y.2=β^2*(u-min s u) :=
    leaf_cov k c _ (by simp [ht,min_eq_right hs]) (clone_own_profile_mono β s hm) x.2 y.2
  rw [clone_static_field_dot hn hβ Z W x y _ _ hZ hW]
  congr 1
  apply Finset.sum_congr rfl
  intro ab _
  by_cases ha : ab.1=ab.2
  · simp [ha]
  · simp [ha]

end SK
end
end
#print axioms SK.clone_static_field_dot
#print axioms SK.clone_original_static_fields_realized

#print axioms SK.clone_static_terminal_norm_floor
