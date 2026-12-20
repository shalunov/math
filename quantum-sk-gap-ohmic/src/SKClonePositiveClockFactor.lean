module
public import SKCloneGroupStaticField
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators MatrixOrder
namespace SK

private theorem clone_rank_add_left (u v w : ClockVector) :
    clockRank (u+v) w = clockRank u w+clockRank v w := by
  apply Lp.ext
  have he := (Measure.quasiMeasurePreserving_fst (μ:=clock) (ν:=clock)).ae_eq (Lp.coeFn_add u v)
  filter_upwards [he,(separated_mem (u+v) w).coeFn_toLp,(separated_mem u w).coeFn_toLp,
    (separated_mem v w).coeFn_toLp,Lp.coeFn_add (clockRank u w) (clockRank v w)] with z hm h₀ h₁ h₂ h
  change (u+v) z.1 = u z.1+v z.1 at hm
  rw [h,Pi.add_apply]
  simp only [clockRank,h₀,h₁,h₂,separableTest,hm,add_mul]

private theorem clone_rank_add_right (u v w : ClockVector) :
    clockRank u (v+w) = clockRank u v+clockRank u w := by
  apply Lp.ext
  have he := (Measure.quasiMeasurePreserving_snd (μ:=clock) (ν:=clock)).ae_eq (Lp.coeFn_add v w)
  filter_upwards [he,(separated_mem u (v+w)).coeFn_toLp,(separated_mem u v).coeFn_toLp,
    (separated_mem u w).coeFn_toLp,Lp.coeFn_add (clockRank u v) (clockRank u w)] with z hm h₀ h₁ h₂ h
  change (v+w) z.2 = v z.2+w z.2 at hm
  rw [h,Pi.add_apply]
  simp only [clockRank,h₀,h₁,h₂,separableTest,hm,mul_add]

private theorem clone_rank_smul_left (a : ℝ) (u v : ClockVector) :
    clockRank (a•u) v=a•clockRank u v := by
  apply Lp.ext
  have he := (Measure.quasiMeasurePreserving_fst (μ:=clock) (ν:=clock)).ae_eq (Lp.coeFn_smul a u)
  filter_upwards [he,(separated_mem (a•u) v).coeFn_toLp,(separated_mem u v).coeFn_toLp,
    Lp.coeFn_smul a (clockRank u v)] with z hm h₀ h₁ h
  change (a•u) z.1=a*(u z.1) at hm
  rw [h,Pi.smul_apply,smul_eq_mul]
  simp only [clockRank,h₀,h₁,separableTest,hm,mul_assoc]

private theorem clone_rank_smul_right (a : ℝ) (u v : ClockVector) :
    clockRank u (a•v)=a•clockRank u v := by
  apply Lp.ext
  have he := (Measure.quasiMeasurePreserving_snd (μ:=clock) (ν:=clock)).ae_eq (Lp.coeFn_smul a v)
  filter_upwards [he,(separated_mem u (a•v)).coeFn_toLp,(separated_mem u v).coeFn_toLp,
    Lp.coeFn_smul a (clockRank u v)] with z hm h₀ h₁ h
  change (a•v) z.2=a*(v z.2) at hm
  rw [h,Pi.smul_apply,smul_eq_mul]
  simp only [clockRank,h₀,h₁,separableTest,hm]
  ring

private theorem clone_rank_sum_left {I : Type*} (s : Finset I) (u : I→ClockVector) (v : ClockVector) :
    clockRank (∑ i∈s,u i) v=∑ i∈s,clockRank (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (clone_rank_smul_left 0 (0:ClockVector) v)
  | insert i s hi IH => simp only [Finset.sum_insert hi,clone_rank_add_left,IH]

private theorem clone_rank_sum_right {I : Type*} (s : Finset I) (u : ClockVector) (v : I→ClockVector) :
    clockRank u (∑ i∈s,v i)=∑ i∈s,clockRank u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (clone_rank_smul_right 0 u (0:ClockVector))
  | insert i s hi IH => simp only [Finset.sum_insert hi,clone_rank_add_right,IH]

def cloneDynamicClockMatrix {I : Type*} (u : I→ClockVector) (A : Kern) : Matrix I I ℝ :=
  fun i j=>inner ℝ (clockRank (u i) (u j)) A

theorem clone_dynamic_clock_matrix_positive {I : Type*} [Fintype I]
    (u : I→ClockVector) {A : Kern} (hA : positiveClock A) :
    (cloneDynamicClockMatrix u A).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    exact hA.1 (u j) (u i)
  · intro q
    have h := hA.2 (∑ i,q i • u i)
    rw [clone_rank_sum_left] at h
    simp_rw [clone_rank_sum_right,clone_rank_smul_left,clone_rank_smul_right,
      sum_inner,real_inner_smul_left] at h
    simp only [cloneDynamicClockMatrix,dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,
      Finset.mul_sum]
    refine h.trans_eq (Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_ )
    ring

/-- The finite covariance of the physical dynamic endpoint
    ρ−T·P₀ is an actual Gram matrix on arbitrary clock test vectors.
    This neither assumes an oracle for positivity nor replaces the
    operator residual by a scalar field. -/
theorem clone_dynamic_clock_factor {I : Type*} [Fintype I]
    (u : I→ClockVector) {A : Kern} (hA : positiveClock A) :
    ∃ B : Matrix I I ℝ, ∀ i j,
      (∑ c,B c i*B c j) = inner ℝ (clockRank (u i) (u j)) A := by
  classical
  have hp := clone_dynamic_clock_matrix_positive u hA
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  refine ⟨B,?_⟩
  intro i j
  have e := congrArg (fun M : Matrix I I ℝ=>M i j) hB
  simpa only [cloneDynamicClockMatrix,Matrix.mul_apply,Matrix.star_apply,star_trivial] using e.symm

end SK
end
end
#print axioms SK.clone_dynamic_clock_matrix_positive
#print axioms SK.clone_dynamic_clock_factor
