module
public import SKCloneGroupTreeCompensation
public import SKTPriceIdentity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {n d k m : ℕ}

def cloneCompensatorSlope (d k : ℕ) (β s : ℝ) (P ρ : Kern) (t : ℕ→ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (cloneCompProfile 1 d k β s P ρ t (j+1)-cloneCompProfile 1 d k β s P ρ t j)

theorem clone_compensator_single_site_scale (n d k : ℕ) (β s : ℝ)
    (P ρ : Kern) (t : ℕ→ℝ) (j : ℕ) :
    Real.sqrt (cloneCompProfile n d k β s P ρ t (j+1)-cloneCompProfile n d k β s P ρ t j) =
      Real.sqrt n * cloneCompensatorSlope d k β s P ρ t j := by
  unfold cloneCompensatorSlope cloneCompProfile
  simp only [Nat.cast_one,one_mul,← mul_sub]
  rw [Real.sqrt_mul (Nat.cast_nonneg n)]

/-- The literal compensation field, including the true dynamic
last jump, is the unchanged scalar cost tree used by the grouped
vector numerator. This is an equality for the actual flat leaf
normalization, not an assumed cascade price. -/
theorem clone_actual_raw_compensator_price [NeZero m]
    (β s : ℝ) (P ρ : Kern) (t : ℕ→ℝ) (c : LeafCode m) :
    cloneRawValue (flat m) 0 (trialLoad k c (cloneCompProfile n d k β s P ρ t)) =
      costAvg (k+1) c (fun j=>Real.sqrt n*cloneCompensatorSlope d k β s P ρ t j)-Real.log m := by
  let R := fun j=>Real.sqrt n*cloneCompensatorSlope d k β s P ρ t j
  let Y := trialLoad k c (cloneCompProfile n d k β s P ρ t)
  have eq (z : Wind m (k+1)→ℝ) :
      gLog (flat m) 0 Y 1 0 z = treeCost c R z-Real.log m := by
    unfold gLog expoZ
    have he (j : Fin m) : gScore 0 Y 1 0 z j=trailSum c R z j := by
      simp only [gScore,Pi.zero_apply,Pi.one_apply,one_mul,zero_mul,add_zero,zero_add]
      exact (Finset.sum_congr rfl fun i _=>mul_comm _ _).trans
        (trial_path_sum k c (cloneCompProfile n d k β s P ρ t) R
          (clone_compensator_single_site_scale n d k β s P ρ t) z j)
    simp_rw [he]
    rw [flat_log_pool]
    rfl
  change (∫ z,gLog (flat m) 0 Y 1 0 z ∂white (Wind m (k+1)))=_
  simp_rw [eq]
  rw [integral_sub (light_int (light_cost c R (k+1))) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  rfl

end SK
end
end
#print axioms SK.clone_actual_raw_compensator_price
