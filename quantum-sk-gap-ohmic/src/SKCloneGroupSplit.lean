module
public import SKCloneGroupCovariance
public import SKTerminalHeat

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators RealInnerProductSpace
namespace SK

/-- Original below-split common Gaussian increment. The cascade
    mass is A/d, not A, because all d clones share this step.
    The identity includes the zero-mass Gibbs expectation. -/
theorem clone_common_mass_step (d w r u : ℝ) (hd : d≠0) (f : ℝ→ℝ) :
    massStep (w/d) r (fun y=>d*f y) u=d*massStep w r f u := by
  by_cases hw : w=0
  · simp only [massStep,hw,zero_div,if_true,integral_const_mul]
  · have e : ∀ x : ℝ, w/d*(d*x)=w*x := fun x=>by field_simp
    simp only [massStep,div_ne_zero hw hd,hw,if_false,e]
    field_simp

theorem clone_independent_group_partition {R Ω : Type*} [Fintype R]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : ℝ) (f : R→Ω→ℝ) :
    (∫ z : R→Ω,Real.exp (w*∑ a,f a (z a)) ∂Measure.pi (fun _ : R=>μ)) =
      ∏ a, (∫ z,Real.exp (w*f a z) ∂μ) := by
  simp_rw [Finset.mul_sum,Real.exp_sum]
  exact integral_fintype_prod_eq_prod (E:=fun _ : R=>Ω) (μ:=fun _ : R=>μ)
    (fun a z=>Real.exp (w*f a z))

theorem clone_independent_group_log {R Ω : Type*} [Fintype R]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : ℝ) (_hw : w≠0) (f : R→Ω→ℝ)
    (hpos : ∀ a,0<(∫ z,Real.exp (w*f a z) ∂μ)) :
    Real.log (∫ z : R→Ω,Real.exp (w*∑ a,f a (z a)) ∂Measure.pi (fun _ : R=>μ))/w =
      ∑ a, Real.log (∫ z,Real.exp (w*f a z) ∂μ)/w := by
  rw [clone_independent_group_partition,Real.log_prod (fun i _=>(hpos i).ne')]
  exact Finset.sum_div ..

/-- Exact common/different-coordinate covariance path from R102
    under the same unit static Hilbert direction. -/
def cloneGroupPath (d : ℕ) (P : Kern) (s t : ℝ) : Fin d×Fin d→Kern :=
  fun ij=> (if ij.1=ij.2 then t else min s t) • P

theorem clone_group_path_as_trace (d : ℕ) (P : Kern) (hP : ‖P‖=1) (β s t : ℝ) :
    cloneGroupXi β (cloneGroupPath d P s t) =
      (β^2/2)*((d:ℝ)*t^2+((d:ℝ)^2-d)*(min s t)^2) := by
  unfold cloneGroupXi cloneGroupPath
  congr 1
  rw [Fintype.sum_prod_type]
  have ht (a b : Fin d) : ‖(if a=b then t else min s t) • P‖^2 =
      (min s t)^2 + (if b=a then t^2-(min s t)^2 else 0) := by
    rw [norm_smul,hP,mul_one,Real.norm_eq_abs,sq_abs]
    by_cases h : a=b
    · subst b
      simp
    · simp [h,Ne.symm h]
  simp_rw [ht,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp
  ring

theorem clone_group_compensate_below (d : ℕ) (hd : 0<d) (P : Kern) (hP : ‖P‖=1)
    (β s t u w : ℝ) (ht : t≤s) (hu : u≤s) :
    (w/d)*(cloneGroupXi β (cloneGroupPath d P s u)-cloneGroupXi β (cloneGroupPath d P s t))/2 =
      (d:ℝ)*β^2*w*(u^2-t^2)/4 := by
  simp_rw [clone_group_path_as_trace d P hP,min_eq_right ht,min_eq_right hu]
  field_simp [Nat.cast_ne_zero.mpr hd.ne']
  ring

theorem clone_group_compensate_above (d : ℕ) (P : Kern) (hP : ‖P‖=1)
    (β s t u w : ℝ) (ht : s≤t) (hu : s≤u) :
    w*(cloneGroupXi β (cloneGroupPath d P s u)-cloneGroupXi β (cloneGroupPath d P s t))/2 =
      (d:ℝ)*β^2*w*(u^2-t^2)/4 := by
  simp_rw [clone_group_path_as_trace d P hP,min_eq_left ht,min_eq_left hu]
  ring

end SK
end
end
#print axioms SK.clone_common_mass_step
#print axioms SK.clone_independent_group_partition
#print axioms SK.clone_group_compensate_below
#print axioms SK.clone_group_compensate_above
