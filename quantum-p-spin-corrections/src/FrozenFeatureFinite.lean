module

public import FrozenSampledPath
public import Paper3.Classical

@[expose] public section

noncomputable section
open Finset MeasureTheory
open scoped Classical

namespace Paper3.FrozenUpper

variable {n p k : ℕ}

def hammingBall (y : Spin n) (R : ℕ) : Finset (Spin n) :=
  univ.filter (fun x => High.dist x y ≤ R)

def capCandidates (p k : ℕ) (y : Spin n) (R : ℕ) (s : ℝ) : Finset (Fin k → Spin n) :=
  univ.filter (fun xs => (∀ j, High.dist (xs j) y ≤ R) ∧ ‖tupleMean p xs‖ ≤ s)

theorem localized_count (p k : ℕ) (y : Spin n) (R : ℕ) (s : ℝ) :
    (capCandidates p k y R s).card ≤ (hammingBall y R).card^k := by
  let f (xs : ↥(capCandidates p k y R s)) (j : Fin k) : ↥(hammingBall y R) :=
    ⟨xs.val j, by
      have h := (Finset.mem_filter.mp xs.property).2.1 j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hi : Function.Injective f := by
    intro xs zs h
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (congrFun h j)
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f hi

def finiteFeatureSum (p k : ℕ) (R : ℕ) (s t : ℝ) (g : Couplings n p) : ℝ :=
  ∑ y : Spin n, ∑ xs ∈ capCandidates p k y R s, Real.exp (t * tupleEnergy g xs)

theorem finiteFeatureSum_nonneg (p k : ℕ) (R : ℕ) (s t : ℝ) (g : Couplings n p) :
    0 ≤ finiteFeatureSum p k R s t g := by
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => (Real.exp_pos _).le))

theorem fractional_finite_sum (hn : 0<n) {R : ℕ} {s t θ B : ℝ}
    (hs : 0≤s) (hθ : 0<θ) (hθ' : θ≤1)
    (hB : ∀ y : Spin n, ((hammingBall y R).card : ℝ)^k ≤ B) :
    (∫ g, finiteFeatureSum p k R s t g ^ θ ∂disorder n p) ≤
      (2:ℝ)^n * B * Real.exp ((n:ℝ)*(θ*t)^2*s^2/4) := by
  let F (g : Couplings n p) : ℝ :=
    ∑ y : Spin n, ∑ xs ∈ capCandidates p k y R s, Real.exp ((θ*t) * tupleEnergy g xs)
  have hpt (g : Couplings n p) : finiteFeatureSum p k R s t g ^ θ ≤ F g := by
    unfold finiteFeatureSum F
    refine (subpower univ _ (fun _ => sum_nonneg (fun _ _ => (Real.exp_pos _).le)) hθ hθ').trans ?_
    apply sum_le_sum
    intro y _
    refine (subpower (capCandidates p k y R s) _ (fun _ => (Real.exp_pos _).le) hθ hθ').trans_eq ?_
    apply sum_congr rfl
    intro xs _
    rw [← Real.exp_mul]
    ring
  have hi (xs : Fin k → Spin n) : Integrable
      (fun g => Real.exp ((θ*t)*tupleEnergy g xs)) (disorder n p) := by
    have he (g : Couplings n p) : (θ*t)*tupleEnergy g xs =
        ∑ j, ((θ*t)*(k:ℝ)⁻¹)*U g (xs j) := by unfold tupleEnergy; rw [← mul_sum]; ring
    simp_rw [he]
    apply Integrable.of_integral_ne_zero
    rw [visitsLaplace]
    positivity
  have hfi : Integrable F (disorder n p) :=
    integrable_finsetSum univ (fun _ _ => integrable_finsetSum _ (fun xs _ => hi xs))
  have hmE (t : ℝ) (xs : Fin k → Spin n) : Measurable (fun g : Couplings n p =>
      Real.exp (t*tupleEnergy g xs)) :=
    (measurable_const.mul ((Finset.measurable_sum univ (fun i _ => ((continuous_apply (xs i)).comp continuous_U).measurable)).const_mul _)).exp
  have hmF : Measurable (finiteFeatureSum (n:=n) p k R s t) :=
    Finset.measurable_sum univ (fun _ _ => Finset.measurable_sum _ (fun xs _ => hmE t xs))
  have hfi' : Integrable (fun g => finiteFeatureSum p k R s t g ^ θ) (disorder n p) := by
    apply hfi.mono'
    · exact ((Real.continuous_rpow_const hθ.le).measurable.comp hmF).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro g
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (finiteFeatureSum_nonneg p k R s t g) _)]
      exact hpt g
  refine (integral_mono hfi' hfi hpt).trans ?_
  unfold F
  rw [integral_finsetSum univ (fun _ _ => integrable_finsetSum _ (fun xs _ => hi xs))]
  calc _ ≤ ∑ y : Spin n, B*Real.exp ((n:ℝ)*(θ*t)^2*s^2/4) := by
           apply sum_le_sum
           intro y _
           rw [integral_finsetSum _ (fun xs _ => hi xs)]
           calc _ ≤ ∑ _xs ∈ capCandidates p k y R s, Real.exp ((n:ℝ)*(θ*t)^2*s^2/4) := by
                    apply sum_le_sum
                    intro xs hxs
                    exact sampled_mgf hn xs hs ((Finset.mem_filter.mp hxs).2.2) (θ*t)
                _ ≤ _ := by
                    simp only [sum_const,nsmul_eq_mul]
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    have h := localized_count p k y R s
                    exact (show ((capCandidates p k y R s).card : ℝ) ≤ _ by exact_mod_cast h).trans (hB y)
       _ = _ := by simp [sum_const,nsmul_eq_mul,card_spin,mul_assoc]

theorem pointwise_sampled_action (hn : 0<n) (hk : 0<k)
    (w : Paths n) (g : Couplings n p) {L A s : ℝ} (hL : 0<L)
    (hA : 0<A) (hbound : ∀ x, |U g x|≤A) (hcap : ‖meanFeature p L w‖≤s)
    (R : ℕ) (hact : Cut.active w ≤ R) :
    Real.exp (action L g w) ≤ Real.exp (2*L*A/Real.sqrt k) *
        ∑ xs ∈ capCandidates p k (initial w) R (s+2/Real.sqrt k),
          Real.exp (L*tupleEnergy g xs) := by
  obtain ⟨xs,hxs,hnorm,ha⟩ := state_discretization hn hk w g hL hA hbound hcap
  have hm : xs ∈ capCandidates p k (initial w) R (s+2/Real.sqrt k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun j => (hxs j).trans hact,hnorm⟩⟩
  have h₁ : Real.exp (action L g w) ≤ Real.exp (2*L*A/Real.sqrt k) *
        Real.exp (L*tupleEnergy g xs) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    exact ha.trans_eq (by ring)
  exact h₁.trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun zs => Real.exp (L*tupleEnergy g zs)) (fun _ _ => (Real.exp_pos _).le) hm) (Real.exp_pos _).le)

end Paper3.FrozenUpper
#print axioms Paper3.FrozenUpper.fractional_finite_sum
#print axioms Paper3.FrozenUpper.pointwise_sampled_action
