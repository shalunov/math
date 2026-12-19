module

public import FrozenFeatureMass

@[expose] public section

noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal Classical

namespace Paper3.FrozenUpper

variable {n p : ℕ}

theorem occupation_meas (L : ℝ) (x : Spin n) : Measurable (fun w : Paths n => occupation L w x) := by
  have hm : Measurable (fun z : Paths n × ℝ => if state z.1 z.2 = x then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun measurable_state measurable_const) measurable_const measurable_const
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem meanFeature_meas (p : ℕ) (L : ℝ) : Measurable (meanFeature (n:=n) p L) := by
  unfold meanFeature
  have hm : Measurable (fun w : Paths n => ∑ x : Spin n, occupation L w x • physical_feature p x) :=
    Finset.measurable_sum univ (fun x _ =>
      (occupation_meas L x).smul (measurable_const (a:=physical_feature p x)))
  exact (measurable_const (a:=L⁻¹)).smul hm

def defective (p : ℕ) (L : ℝ) (R : ℕ) (s : ℝ) : Set (Paths n) :=
  {w | Cut.active w ≤ R ∧ ‖meanFeature p L w‖ ≤ s}

theorem defective_meas (p : ℕ) (L : ℝ) (R : ℕ) (s : ℝ) :
    MeasurableSet (defective (n:=n) p L R s) :=
  (measurableSet_le (Cut.active_meas n) measurable_const).inter
    (measurableSet_le (meanFeature_meas p L).norm measurable_const)

theorem defective_trace_sampled (hn : 0<n) {k : ℕ} (hk : 0<k)
    {L Γ A s u : ℝ} (hL : 0<L) (hΓ : 0≤Γ) (hA : 0<A) (hu : 0≤u)
    (g : Couplings n p) (hbound : ∀ x, |U g x| ≤ A) (R : ℕ) :
    Cut.piece L Γ g (defective p L R s) ≤
      Real.exp (2*L*A/Real.sqrt k+u*R)*(activeMass L Γ u/2)^n *
      finiteFeatureSum p k R (s+2/Real.sqrt k) L g := by
  let η := bareN n L Γ
  let S (y : Spin n) := ∑ xs ∈ capCandidates p k y R (s+2/Real.sqrt k), Real.exp (L*tupleEnergy g xs)
  let H (w : Paths n) := ∑ y : Spin n, S y * (∏ i, initTilt (y i) u (w i))
  let c := Real.exp (2*L*A/Real.sqrt k+u*R)
  have hfin : IsFiniteMeasure (bare L Γ) := ⟨by rw [bare_mass hL.le hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hN : IsFiniteMeasure η := ⟨by dsimp [η]; rw [bareN_mass n hL.le hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hH : Integrable H η := by
    apply integrable_finsetSum
    intro y _
    have hm : Measurable (fun w : Paths n => ∏ i, initTilt (y i) u (w i)) :=
      Finset.measurable_prod univ (fun i _ => (initTilt_meas (y i) u).comp (measurable_pi_apply i))
    refine (Integrable.of_bound hm.aestronglyMeasurable (1:ℝ) ?_).const_mul (S y)
    apply ae_of_all
    intro w
    change ‖∏ i, initTilt (y i) u (w i)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg (fun _ _ => initTilt_nn _ _ _))]
    apply Finset.prod_le_one₀ (fun _ _ => initTilt_nn _ _ _)
    intro i _
    unfold initTilt
    split
    · split
      · rfl
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    · norm_num
  have hHn (w : Paths n) : 0 ≤ H w := by
    unfold H S
    exact sum_nonneg fun y _ => mul_nonneg
      (sum_nonneg fun _ _ => (Real.exp_pos _).le)
      (prod_nonneg fun _ _ => initTilt_nn _ _ _)
  have hp : Cut.piece L Γ g (defective p L R s) ≤
      ∫ w in defective p L R s, c*H w ∂η := by
    unfold Cut.piece
    apply integral_mono_ae ((reward_integrable g hL.le hΓ).restrict) ((hH.const_mul _).restrict)
    filter_upwards [ae_restrict_mem (μ:=η) (defective_meas p L R s)] with w hw
    obtain ⟨ha,hd⟩ : Cut.active w ≤ R ∧ ‖meanFeature p L w‖ ≤ s := hw
    change Real.exp (action L g w) ≤ c*H w
    have hi : S (initial w) * (∏ i, initTilt ((initial w) i) u (w i)) ≤ H w := by
      exact single_le_sum (f:=fun y => S y * (∏ i, initTilt (y i) u (w i)))
        (fun y _ => mul_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le)
          (prod_nonneg fun _ _ => initTilt_nn _ _ _)) (mem_univ _)
    have hz : 0 ≤ S (initial w) := sum_nonneg fun _ _ => (Real.exp_pos _).le
    have hs : Real.exp (2*L*A/Real.sqrt k) ≤ c * Real.exp (-u*(Cut.active w:ℝ)) := by
      unfold c
      rw [← Real.exp_add,Real.exp_le_exp]
      have haa : (Cut.active w:ℝ) ≤ R := by exact_mod_cast ha
      nlinarith only [mul_le_mul_of_nonneg_left haa hu]
    calc _ ≤ Real.exp (2*L*A/Real.sqrt k) * S (initial w) :=
             pointwise_sampled_action hn hk w g hL hA hbound hd R ha
         _ ≤ c*Real.exp (-u*(Cut.active w:ℝ))*S (initial w) := mul_le_mul_of_nonneg_right hs hz
         _ ≤ c*H w := by
             rw [initTilt_value, if_pos rfl] at hi
             rw [mul_assoc,mul_comm (Real.exp _) (S _)]
             exact mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
  refine hp.trans ((integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (fun w => mul_nonneg (Real.exp_pos _).le (hHn w))) (hH.const_mul c)).trans_eq ?_)
  rw [integral_const_mul]
  change c * (∫ w, ∑ y : Spin n, S y * (∏ i, initTilt (y i) u (w i)) ∂η) = _
  rw [integral_finsetSum univ]
  · simp_rw [integral_const_mul, show ∀ y : Spin n, (∫ w, ∏ i, initTilt (y i) u (w i) ∂η) =
       (activeMass L Γ u/2)^n from fun y => product_initTilt hL.le hΓ u y, ← sum_mul]
    unfold finiteFeatureSum
    ring
  · intro y _
    exact (product_initTilt_integrable hL.le hΓ u y).const_mul (S y)

end Paper3.FrozenUpper
#print axioms Paper3.FrozenUpper.defective_trace_sampled
