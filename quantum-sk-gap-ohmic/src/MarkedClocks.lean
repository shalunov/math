module
public import MarkedEuler


/-! Timing -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

def gaps : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity fun t => ENNReal.ofReal (Real.exp (-1*t))

theorem gap_probability : IsProbabilityMeasure gaps := by
  constructor
  rw [gaps,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0) 0)
      (ae_of_all _ fun u => (Real.exp_pos _).le),
    integral_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0)]
  norm_num

theorem gap_positive : ∀ᵐ t ∂gaps, 0 < t :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

variable {R : Type*} [Ring R] [Algebra ℝ R] (p : Clock R) (K : ℝ → R) (A : ℕ → R)

def timed (u : ℕ → ℝ) (q : ℕ) : R :=
  Nat.rec (A 0) (fun r X => X * (K (u r) - p.D) * A (r+1)) q

/-- Test the weak resolvent equation only after finite signed prefixes. -/
def laplaceClock :=
  ∀ u : ℕ → ℝ, (∀ i, 0 < u i) → ∀ q Y,
    Integrable (fun t => p.φ (timed p K A u q*K t*Y)) gaps ∧
    p.φ (timed p K A u q*p.T*Y) =
      ∫ t, p.φ (timed p K A u q*K t*Y) ∂gaps

theorem centered_gap (h : laplaceClock p K A) (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) (q : ℕ) (Y : R) :
    p.φ (timed p K A u q*(p.T-p.D)*Y) =
      ∫ t, p.φ (timed p K A u q*(K t-p.D)*Y) ∂gaps := by
  have := gap_probability
  simp only [mul_sub,sub_mul,map_sub]
  rw [integral_sub (h u hu q Y).1 (integrable_const _),(h u hu q Y).2]
  simp

def later (u : ℕ → ℝ) (i j : ℕ) :=
  Nat.rec (motive := fun _ => ℕ → R) (fun _ => 1)
    (fun _ f r => K (u r) * A (r+1) * f (r+1)) (j-i) i

def timedBlock (u : ℕ → ℝ) (i j : ℕ) :=
  if i ≤ j then p.φ (A i * later K A u i j) else 1

theorem timed_coefficient (u : ℕ → ℝ) :
    (fun q => p.φ (timed p K A u q)) = coefficient (timedBlock p K A u) := by
  have v : Clocks p.φ p.D (fun r => K (u r)) A (timed p K A u) (later K A u) := by
    refine ⟨p.split,rfl,fun _ => rfl,fun j => by simp [later],?_⟩
    intro i j h
    unfold later
    rw [show j-i = j-(i+1)+1 by omega]
  apply unique_coefficient
  intro j
  refine Eq.trans ?_ (clock_recurrence v j)
  unfold Transfer.residual
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro r hr
  have l : r+1 ≤ j := Finset.mem_range.mp hr
  rw [timedBlock,if_pos l]

theorem timed_congr {u v : ℕ → ℝ} {q : ℕ} (h : ∀ i < q, u i = v i) :
    timed p K A u q = timed p K A v q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change timed p K A u q * (K (u q) - p.D) * A (q+1) =
      timed p K A v q * (K (v q) - p.D) * A (q+1)
    rw [ih (fun i l => h i (by omega)),h q (by omega)]

/-- Integrate a single gap at a time, keeping the whole signed word.
    No product of total variations of the centered transitions appears. -/
theorem average_prefix (h : laplaceClock p K A) {C : ℝ} (q : ℕ) (Y : R)
    (bound : ∀ u : ℕ → ℝ, (∀ r, 0 < u r) → |p.φ (timed p K A u q * Y)| ≤ C) :
    |p.φ (front (p.T-p.D) A q * Y)| ≤ C := by
  have := gap_probability
  induction q generalizing Y with
  | zero => exact bound (fun _ => 1) (fun _ => zero_lt_one)
  | succ q ih =>
    change |p.φ (front (p.T-p.D) A q * (p.T-p.D) * A (q+1) * Y)| ≤ C
    rw [mul_assoc,mul_assoc]
    apply ih
    intro u hu
    rw [← mul_assoc, centered_gap p K A h u hu,← Real.norm_eq_abs]
    apply le_trans (norm_integral_le_of_norm_le (integrable_const C) ?_)
    · simp
    filter_upwards [gap_positive] with t ht
    let v := Function.update u q t
    have hv (i) : 0 < v i := by
      by_cases e : i = q
      · simpa [v,e] using ht
      · simpa [v,e] using hu i
    have e : timed p K A u q = timed p K A v q :=
      timed_congr p K A (fun i l => by simp [v,l.ne])
    rw [Real.norm_eq_abs,e,← mul_assoc]
    have r := bound v hv
    change |p.φ (timed p K A v q * (K (v q)-p.D) * A (q+1) * Y)| ≤ C at r
    rw [show v q = t by simp [v]] at r
    exact r

theorem average_signed (h : laplaceClock p K A) {C : ℝ} (q : ℕ)
    (bound : ∀ u : ℕ → ℝ, (∀ r, 0 < u r) → |coefficient (timedBlock p K A u) q| ≤ C) :
    |signed p A q| ≤ C := by
  unfold signed
  rw [← mul_one (front _ _ _)]
  apply average_prefix p K A h
  intro u hu
  rw [mul_one]
  exact (congrFun (timed_coefficient p K A u) q).symm ▸ bound u hu

end Marked
end
end


/-! Mixing -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n N L : ℕ}

theorem segment_bound {f : Field n → ℝ} (d : Differentiable ℝ f)
    (v : Field n) (h : ∀ x i, |partials f x i| ≤ v i)
    {x y : Field n} {C : ℝ} (s : ∀ i, |x i - y i| ≤ C) :
    |f x - f y| ≤ (∑ i, v i) * C := by
  let u (t : ℝ) := y + t • (x - y)
  have a (t : ℝ) : HasDerivAt u (x-y) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x-y)).const_add y
  have b (t : ℝ) := along d (a t)
  have e : ‖f (u 1) - f (u 0)‖ ≤ (∑ i, v i) * C := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (b t).hasDerivWithinAt)
    intro t _
    rw [Real.norm_eq_abs,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul,Pi.sub_apply]
    exact mul_le_mul (h _ i) (s i) (abs_nonneg _) ((abs_nonneg _).trans (h (u t) i))
  simpa [u,Real.norm_eq_abs] using e

variable (p : Scheme n N L)
def rate := 1-p.d + p.d*(eu p.Γ p.δ * bu p.K p.δ)

theorem rate_interval (hi : Integrable p.K)
    (fine : eu p.Γ p.δ * bu p.K p.δ < 1) (d : 0 < p.d) :
    rate p ∈ Set.Ico (0:ℝ) 1 := by
  have m := margin p.a p.b (bath_profile p.sk hi) p.mesh fine
  exact ⟨add_nonneg (sub_nonneg.mpr p.dt.2) (mul_nonneg d.le (mul_nonneg m.e0 m.b0)),
    by unfold rate; linarith [mul_lt_mul_of_pos_left fine d]⟩

theorem force_contract (hi : Integrable p.K)
    (fine : eu p.Γ p.δ * bu p.K p.δ < 1) {x y : Field n} {C : ℝ}
    (s : ∀ i, |x i - y i| ≤ C) (i : Fin (n+1)) :
    |force p.Γ p.δ p.h x i - force p.Γ p.δ p.h y i| ≤ eu p.Γ p.δ * C := by
  have m := margin p.a p.b (bath_profile p.sk hi) p.mesh fine
  apply (segment_bound (force_diff p.a p.b p.h i) (p.E i) _ s).trans
    (mul_le_mul_of_nonneg_right (m.er i) ((abs_nonneg _).trans (s i)))
  intro g j
  rw [force_partial p.a p.b]
  have r := response_bounds p.a p.b p.mesh p.h g
  rw [abs_of_nonneg (r.1 i j)]
  exact r.2 i j

theorem drift_contract (hi : Integrable p.K)
    (fine : eu p.Γ p.δ * bu p.K p.δ < 1) {x y : Field n} {C : ℝ}
    (s : ∀ i, |x i - y i| ≤ C) (i : Fin (n+1)) :
    |p.drift x i - p.drift y i| ≤ rate p * C := by
  have m := margin p.a p.b (bath_profile p.sk hi) p.mesh fine
  have c := (abs_nonneg _).trans (s i)
  have r : |p.B.mulVec (force p.Γ p.δ p.h x) i - p.B.mulVec (force p.Γ p.δ p.h y) i| ≤
      bu p.K p.δ * (eu p.Γ p.δ * C) := by
    rw [← Pi.sub_apply, ← mulVec_sub]
    apply le_trans _ (mul_le_mul_of_nonneg_right (m.br i) (mul_nonneg m.e0 c))
    rw [sum_mul,mulVec,dotProduct]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul,abs_of_nonneg (bath_positive p i j)]
    exact mul_le_mul_of_nonneg_left (force_contract p hi fine s j) (bath_positive p i j)
  unfold Scheme.drift rate
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr p.dt.2),abs_of_nonneg p.dt.1]
  apply (add_le_add (mul_le_mul_of_nonneg_left (s i) (sub_nonneg.mpr p.dt.2))
    (mul_le_mul_of_nonneg_left r p.dt.1)).trans_eq
  ring

def startAt (x : Field n) : Scheme n N L := { p with init := x }

theorem coupled_state (hi : Integrable p.K)
    (fine : eu p.Γ p.δ * bu p.K p.δ < 1) (x y : Field n) {C : ℝ}
    (s : ∀ i, |x i - y i| ≤ C) (u : Field N) (t : ℕ) (i : Fin (n+1)) :
    |(startAt p x).state t u i - (startAt p y).state t u i| ≤ rate p ^ t * C := by
  induction t generalizing i with
  | zero => simpa [Scheme.state,startAt] using s i
  | succ t ih =>
    rw [state_succ,state_succ,show (startAt p y).draw = (startAt p x).draw from rfl,
      show (startAt p y).W = (startAt p x).W from rfl,show (startAt p y).d = (startAt p x).d from rfl,
      add_sub_add_right_eq_sub,pow_succ',mul_assoc]
    exact drift_contract p hi fine ih i

theorem coupled_link (hi : Integrable p.K)
    (fine : eu p.Γ p.δ * bu p.K p.δ < 1) (x y : Field n) {C : ℝ}
    (s : ∀ i, |x i - y i| ≤ C) (u : Field N) (t : ℕ) (i j : Fin (n+1)) :
    |observe (startAt p x) i j t u - observe (startAt p y) i j t u| ≤
      (∑ k, weightMark p i j k) * (rate p ^ t * C) := by
  apply segment_bound (link_diff p.a p.b p.h p.x i j) _ _ (coupled_state p hi fine x y s u t)
  intro g k
  obtain ⟨w,q,l⟩ := normalized_mark p.a p.b p.mesh p.h g i j k
  rw [(partial_deriv (link_diff p.a p.b p.h p.x i j) g k).unique q]
  exact l

end Marked
end
end

/-! BlocksMix -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n N L : ℕ}

theorem bounded_products (I : Finset ℕ) (f : ℕ → ℝ) (h : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    |∏ i ∈ I, f i| ≤ 1 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I e ih =>
    rw [prod_insert e,abs_mul,abs_of_nonneg (h i).1]
    exact mul_le_one₀ (h i).2 (abs_nonneg _) ih

theorem product_difference (I : Finset ℕ) (f g : ℕ → ℝ)
    (h : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (l : ∀ i, g i ∈ Set.Icc (0:ℝ) 1) :
    |(∏ i ∈ I, f i) - (∏ i ∈ I, g i)| ≤ ∑ i ∈ I, |f i-g i| := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I e ih =>
    rw [prod_insert e,prod_insert e,sum_insert e,
      show f i * (∏ a ∈ I, f a) - g i * (∏ a ∈ I, g a) =
        (f i-g i) * (∏ a ∈ I, f a) + g i * ((∏ a ∈ I, f a) - (∏ a ∈ I, g a)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (l i).1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (bounded_products I f h))
      ((mul_le_of_le_one_left (abs_nonneg _) (l i).2).trans ih)

variable (p : Scheme n N L) (i j : ℕ → Fin (n+1)) (t : ℕ → ℕ)
theorem observable_integrable (I : Finset ℕ) :
    Integrable (observable p i j t I) (gaussian N) := by
  have := gaussian_prob N
  apply (integrable_const (1:ℝ)).mono'
  · exact (Finset.measurable_prod I (fun _ _ =>
      (observed_diff p _ _ _).continuous.measurable)).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact bounded_products I _ fun r => observed_unit p _ _ _ _

theorem coupled_blocks (hi : Integrable p.K)
    (fine : eu p.Γ p.δ * bu p.K p.δ < 1) (x y : Field n) {C : ℝ}
    (s : ∀ a, |x a - y a| ≤ C) (r v : ℕ) :
    |moments (startAt p x) i j t r v - moments (startAt p y) i j t r v| ≤
      ∑ k ∈ Finset.Ico r (v+1), (∑ a, weightMark p (i k) (j k) a) * (rate p ^ t k * C) := by
  have := gaussian_prob N
  unfold moments
  rw [← integral_sub (observable_integrable _ _ _ _ _) (observable_integrable _ _ _ _ _),
    ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le (integrable_const
    (∑ k ∈ Finset.Ico r (v+1), (∑ a, weightMark p (i k) (j k) a) * (rate p ^ t k * C))) ?_) ?_
  case refine_2 => simp
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact (product_difference _ (fun k => observations (startAt p x) i j t k z)
    (fun k => observations (startAt p y) i j t k z)
    (fun k => observed_unit _ _ _ _ _) (fun k => observed_unit _ _ _ _ _)).trans
      (sum_le_sum fun k _ => coupled_link p hi fine x y s z (t k) (i k) (j k))

end Marked
end
end

/-! GibbsLink -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Matrix

variable {n : ℕ} {Γ δ : ℝ} {K : ℝ → ℝ} {x : Field n}

theorem op_ok (W : Sq n) (a : 0 < Γ) (d : 0 < δ) (m : regular δ x) (h : ℝ)
    (s : Stationary (tests (Field n))) (i j : Fin (n+1)) :
    (posterior s).ok (op W a d m h i j) := by
  unfold op
  apply operator_ok

theorem coefficient_zero (a : 0 < Γ) (d : 0 < δ) (m : regular δ x) (h : ℝ)
    [IsProbabilityMeasure (noiseLaw Γ δ h K x)]
    (T : Module.End ℝ (tests (Field n)))
    (pos : ∀ v, 0 ≤ v → 0 ≤ T v)
    (one : T (constTest (Field n)) = constTest (Field n))
    (inv : ∀ v, expect (noiseLaw Γ δ h K x) (T v) = expect (noiseLaw Γ δ h K x) v)
    (i j : Fin (n+1)) :
    coeff (posterior (station (noiseLaw Γ δ h K x) T pos one inv))
      (op (root x δ K) a d m h) (freeMatrix Γ δ x) (bathMatrix x δ K) T 0 i j =
      ∫ u, δ * cov (condLaw Γ δ h K x u) i j ∂noiseLaw Γ δ h K x := by
  rw [coeff,term,pow_zero,one_mul,compress,of_apply]
  change (∫ u, ((insertLinks (op (root x δ K) a d m h) (freeMatrix Γ δ x) i j)
    (constTest (Field n))).val u ∂noiseLaw Γ δ h K x) = _
  apply integral_congr_ae
  filter_upwards with u
  rw [applied,show (constTest (Field n)).val u = 1 from rfl,mul_one]
  rfl

/-- The discrepancy is exactly the posterior covariance minus the positive-order
    part of the ordinary series. No covariance identity is supplied as data. -/
theorem gibbs_residual (a : 0 < Γ) (d : 0 < δ) (m : regular δ x) (h : ℝ)
    (sk : Spectral K) (hi : Integrable K) (fine : eu Γ δ * bu K δ < 1)
    [IsProbabilityMeasure (noiseLaw Γ δ h K x)]
    (T : Module.End ℝ (tests (Field n)))
    (pos : ∀ v, 0 ≤ v → 0 ≤ T v)
    (one : T (constTest (Field n)) = constTest (Field n))
    (inv : ∀ v, expect (noiseLaw Γ δ h K x) (T v) = expect (noiseLaw Γ δ h K x) v)
    (i j : Fin (n+1)) :
    let c := posterior (station (noiseLaw Γ δ h K x) T pos one inv)
    let A := op (root x δ K) a d m h
    let E := freeMatrix Γ δ x
    let B := bathMatrix x δ K
    spinMatrix Γ δ h K x i j - response c A E B T i j =
      (∫ u, centeredForce Γ δ h K x i u * centeredForce Γ δ h K x j u
        ∂noiseLaw Γ δ h K x) - ∑' r, coeff c A E B T (r+1) i j := by
  let s := station (noiseLaw Γ δ h K x) T pos one inv
  let A := op (root x δ K) a d m h
  have o : ∀ i j, (posterior s).ok (A i j) := op_ok _ a d m h s
  have y := coeff_sum (normalized_grid d (bath_profile sk hi) x o)
    (margin a d (bath_profile sk hi) m fine) (L:=T) (Or.inl rfl) i j
  dsimp only
  rw [response,of_apply,y.tsum_eq_zero_add,coefficient_zero a d m h T pos one inv,
    gibbs_decomposition a d h sk m]
  abel

end Marked
end
end

/-! Integrate -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ} {U R : ℕ → ℕ} (P : ∀ a, Scheme n (U a) (R a))
    (i j : ℕ → Fin (n+1)) (t : ℕ → ℕ → ℕ)

/-- The deterministic starting state can be changed at vanishing cost
    when the prehistory is long on the contraction scale. -/
theorem start_irrelevant (y : ∀ a, (P a).x = (P 0).x)
    (f : ∀ a, (P a).K = (P 0).K)
    (g : ∀ a, (P a).Γ = (P 0).Γ)
    (m : ∀ a, (P a).δ = (P 0).δ)
    (fine : eu (P 0).Γ (P 0).δ * bu (P 0).K (P 0).δ < 1)
    (hi : Integrable (P 0).K) (x z : Field n)
    (mix : ∀ k, Tendsto (fun a => rate (P a) ^ t a k) atTop (𝓝 0)) (r v : ℕ) :
    Tendsto (fun a => moments (startAt (P a) x) i j (t a) r v -
      moments (startAt (P a) z) i j (t a) r v) atTop (𝓝 0) := by
  let C := ∑ b, |x b-z b|
  have c (b) : |x b-z b| ≤ C := single_le_sum (f:=fun b => |x b-z b|) (fun _ _ => abs_nonneg _) (mem_univ b)
  have h (k : ℕ) := ((mix k).mul_const C).const_mul
    (∑ b, weightMark (P 0) (i k) (j k) b)
  have w := tendsto_finsetSum (Finset.Ico r (v+1)) (fun k _ => h k)
  simp only [zero_mul,mul_zero,sum_const_zero] at w
  apply squeeze_zero_norm _ w
  intro a
  have q := coupled_blocks (P a) i j (t a) (by rw [f a];exact hi)
    (by rw [g a,m a,f a];exact fine) x z c r v
  have e (k b) : weightMark (P a) (i k) (j k) b = weightMark (P 0) (i k) (j k) b := by
    unfold weightMark
    rw [g a,y a,m a]
  simpa only [Real.norm_eq_abs,e] using q

/-- Average over all independent exponential gaps after the finite ordered
    interval cancellation. The convergence premise concerns uncentered blocks
    at fixed gaps. It contains no estimate on centered products. -/
theorem averaged_cut {S : Type*} [Ring S] [Algebra ℝ S]
    (c : Clock S) (K : ℝ → S) (A : ℕ → S) (lap : laplaceClock c K A)
    (y : ∀ a, (P a).x = (P 0).x)
    (f : ∀ a, (P a).K = (P 0).K)
    (g : ∀ a, (P a).Γ = (P 0).Γ)
    (m : ∀ a, (P a).δ = (P 0).δ)
    (dt : Tendsto (fun a => (P a).d) atTop (𝓝 0))
    (fine : eu (P 0).Γ (P 0).δ * bu (P 0).K (P 0).δ < 1)
    (hi : Integrable (P 0).K)
    (z : ∀ u : ℕ → ℝ, (∀ l, 0 < u l) → ∃ t : ℕ → ℕ → ℕ, (∀ a l, t a l ≤ R a) ∧
      ∀ r s, Tendsto (fun a => moments (P a) i j (t a) r s) atTop
        (𝓝 (timedBlock c K A u r s)))
    {k q : ℕ} (hk : 0 < k) (h : k ≤ q) :
    |signed c A q| ≤ min 1 (cutCost (P 0) i j k q) := by
  apply average_signed c K A lap
  intro u hu
  obtain ⟨v,b,l⟩ := z u hu
  exact limit_cut P i j v y f g m dt b fine hi l hk h

end Marked
end
end

/-! Reversible -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def innerTest (v w : tests Ω) := ∫ x, v.val x * w.val x ∂μ

theorem inner_integrable (v w : tests Ω) :
    Integrable (fun x => v.val x * w.val x) μ := by
  obtain ⟨h,r,b⟩ := v.property
  obtain ⟨l,s,c⟩ := w.property
  apply (integrable_const (r*s)).mono' (h.mul l).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact mul_le_mul (b x) (c x) (abs_nonneg _) ((abs_nonneg _).trans (b x))

theorem inner_sub (v w z : tests Ω) :
    innerTest μ v (w-z) = innerTest μ v w - innerTest μ v z := by
  unfold innerTest
  rw [← integral_sub (inner_integrable μ v w) (inner_integrable μ v z)]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_sub _ _ _)

omit [IsProbabilityMeasure μ] in
theorem inner_comm (v w : tests Ω) : innerTest μ v w = innerTest μ w v :=
  integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

def balanced (A : Module.End ℝ (tests Ω)) :=
  ∀ v w, innerTest μ v (A w) = innerTest μ (A v) w

theorem balanced_sub {A B : Module.End ℝ (tests Ω)}
    (a : balanced μ A) (b : balanced μ B) : balanced μ (A-B) := by
  intro v w
  change innerTest μ v (A w-B w) = innerTest μ (A v-B v) w
  rw [inner_sub,a,b,inner_comm μ (_-_) w,inner_sub,
    inner_comm μ w (A v),inner_comm μ w (B v)]

omit [IsProbabilityMeasure μ] in
theorem balanced_mark {f : Ω → ℝ} (h : Measurable f) (b : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    balanced μ (markOp f h b) := by
  intro v w
  apply integral_congr_ae
  filter_upwards with x
  exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

theorem inner_one (w : tests Ω) :
    innerTest μ (constTest Ω) w = expect μ w := by
  simp [innerTest,constTest,expect]

theorem balanced_constant : balanced μ ((expect μ).smulRight (constTest Ω)) := by
  intro v w
  have e (a b : tests Ω) :
      innerTest μ a (((expect μ).smulRight (constTest Ω)) b) = expect μ a * expect μ b := by
    change (∫ x, a.val x * (expect μ b * 1) ∂μ) = _
    rw [mul_one,integral_mul_const]
    rfl
  rw [e,inner_comm μ _ w,e,mul_comm]

/-- A reversible family on bounded tests, extended arbitrarily by the identity
    at negative times. No generator, PDE or convergence assumptions. -/
structure Family (μ : Measure Ω) where
  U : ℝ → Module.End ℝ (tests Ω)
  mono : ∀ t, Monotone (U t)
  unit : ∀ t, U t (constTest Ω) = constTest Ω
  joint : ∀ v, Measurable (fun z : Ω × ℝ => (U z.2 v).val z.1)
  symm : ∀ t, balanced μ (U t)

variable {μ} (F : Family μ)
omit [IsProbabilityMeasure μ] in
theorem action_bound (v : tests Ω) {C : ℝ} (b : ∀ x, |v.val x| ≤ C) (t : ℝ) (x : Ω) :
    |(F.U t v).val x| ≤ C := by
  have l : (-C) • constTest Ω ≤ v := fun y => by
    change -C * (1:ℝ) ≤ v.val y
    rw [mul_one]; exact (abs_le.mp (b y)).1
  have r : v ≤ C • constTest Ω := fun y => by
    change v.val y ≤ C * (1:ℝ)
    rw [mul_one]; exact (abs_le.mp (b y)).2
  have a := F.mono t l
  have u := F.mono t r
  rw [map_smul,F.unit] at a u
  exact abs_le.mpr ⟨by simpa [constTest] using a x,by simpa [constTest] using u x⟩

omit [IsProbabilityMeasure μ] in
theorem action_int (v : tests Ω) (x : Ω) : Integrable (fun t => (F.U t v).val x) gaps := by
  have := gap_probability
  obtain ⟨_,C,b⟩ := v.property
  have m : Measurable (fun t => (F.U t v).val x) :=
    (F.joint v).comp (measurable_const.prodMk measurable_id)
  exact (integrable_const C).mono' m.aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact action_bound F v b t x)

def averagedOp : Module.End ℝ (tests Ω) where
  toFun v := ⟨fun x => ∫ t, (F.U t v).val x ∂gaps, by
    have := gap_probability
    obtain ⟨_,C,b⟩ := v.property
    refine ⟨(StronglyMeasurable.integral_prod_right
      (f:=fun x t => (F.U t v).val x) (ν:=gaps) (F.joint v).stronglyMeasurable).measurable,C,?_⟩
    intro x
    rw [← Real.norm_eq_abs]
    have u := norm_integral_le_of_norm_le_const (μ:=gaps) (C:=C)
      (f:=fun t => (F.U t v).val x)
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact action_bound F v b t x)
    simpa using u⟩
  map_add' v w := by
    apply Subtype.ext
    funext x
    simp only [map_add]
    exact integral_add (action_int F v x) (action_int F w x)
  map_smul' a v := by
    apply Subtype.ext
    funext x
    simp only [map_smul]
    exact integral_const_mul a _

end Marked
end
end

/-! StationaryGaps -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (F : Family μ)

theorem weak_average (v w : tests Ω) :
    Integrable (fun t => innerTest μ v (F.U t w)) gaps ∧
    innerTest μ v (averagedOp F w) = ∫ t, innerTest μ v (F.U t w) ∂gaps := by
  have := gap_probability
  obtain ⟨mv,r,b⟩ := v.property
  obtain ⟨_,s,c⟩ := w.property
  have i : Integrable (Function.uncurry (fun x t => v.val x * (F.U t w).val x)) (μ.prod gaps) := by
    apply (integrable_const (r*s)).mono'
    · exact ((mv.comp measurable_fst).mul (F.joint w)).aestronglyMeasurable
    filter_upwards with z
    change ‖v.val z.1 * (F.U z.2 w).val z.1‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (b z.1) (action_bound F w c _ _) (abs_nonneg _) ((abs_nonneg _).trans (b z.1))
  refine ⟨i.integral_prod_right,?_⟩
  unfold innerTest
  rw [← integral_integral_swap i]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_const_mul]
  rfl

omit [IsProbabilityMeasure μ] in
theorem averaged_pos (v : tests Ω) (h : 0 ≤ v) : 0 ≤ averagedOp F v := by
  intro x
  apply integral_nonneg
  intro t
  have e := F.mono t h
  rw [map_zero] at e
  exact e x

omit [IsProbabilityMeasure μ] in
theorem averaged_one : averagedOp F (constTest Ω) = constTest Ω := by
  have := gap_probability
  apply Subtype.ext
  funext x
  change (∫ t, (F.U t (constTest Ω)).val x ∂gaps) = _
  simp [F.unit]

theorem averaged_invariant (w : tests Ω) : expect μ (averagedOp F w) = expect μ w := by
  have := gap_probability
  rw [← inner_one,(weak_average F _ _).2]
  have e (t : ℝ) : innerTest μ (constTest Ω) (F.U t w) = expect μ w := by
    rw [F.symm t,F.unit,inner_one]
  simp_rw [e]
  simp

def sampledStation := station μ (averagedOp F) (averaged_pos F) (averaged_one F)
  (averaged_invariant F)

theorem reverse_prefix (A : ℕ → Module.End ℝ (tests Ω)) (a : ∀ i, balanced μ (A i))
    (u : ℕ → ℝ) (q : ℕ) :
    ∃ v : tests Ω, ∀ w, expect μ (timed (posterior (sampledStation F)) F.U A u q w) =
      innerTest μ v w := by
  induction q with
  | zero =>
    refine ⟨A 0 (constTest Ω),fun w => ?_⟩
    change expect μ (A 0 w) = _
    rw [← inner_one,a 0]
  | succ q ih =>
    let p := posterior (sampledStation F)
    have e : balanced μ (F.U (u q) - p.D) :=
      balanced_sub μ (F.symm _) (balanced_constant μ)
    obtain ⟨v,h⟩ := ih
    refine ⟨A (q+1) ((F.U (u q) - p.D) v),fun w => ?_⟩
    change expect μ (timed p F.U A u q ((F.U (u q) - p.D) (A (q+1) w))) = _
    rw [h,e,a (q+1)]

theorem laplace_signed (A : ℕ → Module.End ℝ (tests Ω)) (a : ∀ i, balanced μ (A i)) :
    laplaceClock (posterior (sampledStation F)) F.U A := by
  intro u _ q Y
  obtain ⟨v,h⟩ := reverse_prefix F A a u q
  let p := posterior (sampledStation F)
  have e (X : Module.End ℝ (tests Ω)) :
      p.φ (timed p F.U A u q * X * Y) = innerTest μ v (X (Y (constTest Ω))) :=
    h _
  unfold p at e
  simp_rw [e]
  exact weak_average F v (Y (constTest Ω))

end Marked
end
end

/-! Exact -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Matrix
variable {n : ℕ} {Γ δ : ℝ} {K : ℝ → ℝ} {x : Field n}

theorem proper_difference {M : Type*} [Ring M] [IsDedekindFiniteMonoid M]
    {Y G B X P : M} (y : Y = X + X * (B * Y)) (g : G = P + P * (B * G)) :
    X-P = (1-P*B)*(Y-G)*(1-B*X) := by
  have e : (1-B*X)*(1+B*Y) = 1 := by
    calc
      _ = 1 + B*(Y-(X+X*(B*Y))) := by noncomm_ring
      _ = _ := by rw [← y,sub_self,mul_zero,add_zero]
  have r : (1-P*B)*(Y-G) = (X-P)*(1+B*Y) := by
    calc
      _ = (X-P)*(1+B*Y) + (Y-(X+X*(B*Y))) - (G-(P+P*(B*G))) := by noncomm_ring
      _ = _ := by rw [← y,← g,sub_self,sub_self,add_zero,sub_zero]
  rw [r,mul_assoc,mul_eq_one_comm.mp e,mul_one]

def remainder (a : 0 < Γ) (d : 0 < δ) (m : regular δ x) (h : ℝ)
    [IsProbabilityMeasure (noiseLaw Γ δ h K x)]
    (F : Family (noiseLaw Γ δ h K x)) : Sq n :=
  let c := posterior (sampledStation F)
  let A := op (root x δ K) a d m h
  Matrix.of fun i j =>
    (∫ u, centeredForce Γ δ h K x i u * centeredForce Γ δ h K x j u
      ∂noiseLaw Γ δ h K x) - ∑' r, coeff c A (freeMatrix Γ δ x) (bathMatrix x δ K)
        c.T (r+1) i j

theorem exact_discrepancy (g : Grid) (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (h : ℝ) (l : ℕ) (fine : eu Γ (g.step l) * bu K (g.step l) < 1)
    [IsProbabilityMeasure (noiseLaw Γ (g.step l) h K (site g l))]
    (F : Family (noiseLaw Γ (g.step l) h K (site g l))) :
    let c := posterior (sampledStation F)
    let A := op (root (site g l) (g.step l) K) a (g.pos l) (sites g l) h
    let E := freeMatrix Γ (g.step l) (site g l)
    let B := finiteBath g K l
    let X := finiteProper g a sk h l
    let P := response c A E B (c.T-c.D)
    (∀ i, variation (site g l) P i ≤ coarseSeries Γ K (g.step l)) ∧
    X-P = (1-P*B)*remainder a (g.pos l) (sites g l) h F*(1-B*X) := by
  intro c A E B X P
  have o : ∀ i j, c.ok (A i j) := op_ok _ a _ _ _ _
  refine ⟨uniform_series a (bath_profile sk hi) g l o fine (Or.inr rfl),?_⟩
  have v : finiteSpin g Γ h K l - response c A E B c.T =
      remainder a (g.pos l) (sites g l) h F := by
    ext i j
    exact gibbs_residual a _ (sites g l) h sk hi fine
      (averagedOp F) (averaged_pos F) (averaged_one F) (averaged_invariant F) i j
  rw [← v]
  exact proper_difference (grid_renewal g a sk h l)
    (signed_renewal (normalized_grid (g.pos l) (bath_profile sk hi) _ o)
      (margin a (g.pos l) (bath_profile sk hi) (sites g l) fine))

theorem op_balanced (W : Sq n) (a : 0 < Γ) (d : 0 < δ) (m : regular δ x)
    (h : ℝ) (μ : Measure (Field n)) (i j : Fin (n+1)) :
    balanced μ (op W a d m h i j) := by
  unfold op
  apply balanced_mark

end Marked
end
end

/-! PosteriorCut -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Matrix
variable {n : ℕ} {U R : ℕ → ℕ} (P : ∀ a, Scheme n (U a) (R a))
    (i j : ℕ → Fin (n+1))

def schemeLaw {N L : ℕ} (p : Scheme n N L) := noiseLaw p.Γ p.δ p.h p.K p.x

theorem scheme_probability {N L : ℕ} (p : Scheme n N L) : IsProbabilityMeasure (schemeLaw p) :=
  posterior_probability p.a p.b p.h p.sk p.x

def posteriorLinks {N L : ℕ} (p : Scheme n N L) (i j : ℕ → Fin (n+1)) (r : ℕ) :=
  op p.W p.a p.b p.mesh p.h (i r) (j r)

/-- Fixed-gap uncentered convergence suffices for the normalized signed bound
    on the actual posterior space. Neither a centered estimate nor the
    resolvent representation of the Gibbs matrix is a premise here. -/
theorem posterior_cut (F : Family (schemeLaw (P 0)))
    (y : ∀ a, (P a).x = (P 0).x)
    (f : ∀ a, (P a).K = (P 0).K)
    (g : ∀ a, (P a).Γ = (P 0).Γ)
    (m : ∀ a, (P a).δ = (P 0).δ)
    (dt : Tendsto (fun a => (P a).d) atTop (𝓝 0))
    (fine : eu (P 0).Γ (P 0).δ * bu (P 0).K (P 0).δ < 1)
    (hi : Integrable (P 0).K)
    {k q : ℕ} (hk : 0 < k) (h : k ≤ q) :
    letI := scheme_probability (P 0)
    let c := posterior (sampledStation F)
    let A := posteriorLinks (P 0) i j
    (∀ u : ℕ → ℝ, (∀ l, 0 < u l) → ∃ t : ℕ → ℕ → ℕ, (∀ a l, t a l ≤ R a) ∧
      ∀ r s, Tendsto (fun a => moments (P a) i j (t a) r s) atTop
        (𝓝 (timedBlock c F.U A u r s))) →
    |signed c A q| ≤ min 1 (cutCost (P 0) i j k q) := by
  let := scheme_probability (P 0)
  intro c A z
  have a : ∀ r, balanced (schemeLaw (P 0)) (A r) := fun r =>
    op_balanced (P 0).W (P 0).a (P 0).b (P 0).mesh (P 0).h _ (i r) (j r)
  exact averaged_cut P i j c F.U A (laplace_signed F A a) y f g m dt fine hi z hk h

end Marked
end
end

/-! Forget -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Matrix
variable {n : ℕ} {U R : ℕ → ℕ} (P : ∀ a, Scheme n (U a) (R a))
    (i j : ℕ → Fin (n+1)) (t : ℕ → ℕ → ℕ)

theorem receding_start (y : ∀ a, (P a).x = (P 0).x)
    (f : ∀ a, (P a).K = (P 0).K)
    (g : ∀ a, (P a).Γ = (P 0).Γ)
    (m : ∀ a, (P a).δ = (P 0).δ)
    (fine : eu (P 0).Γ (P 0).δ * bu (P 0).K (P 0).δ < 1)
    (hi : Integrable (P 0).K) (x z : Field n)
    (past : ∀ k, Tendsto (fun a => (t a k:ℝ)*(P a).d) atTop atTop) (r v : ℕ) :
    Tendsto (fun a => moments (startAt (P a) x) i j (t a) r v -
      moments (startAt (P a) z) i j (t a) r v) atTop (𝓝 0) := by
  apply start_irrelevant P i j t y f g m fine hi x z _ r v
  intro k
  let ρ := eu (P 0).Γ (P 0).δ * bu (P 0).K (P 0).δ
  have b := margin (P 0).a (P 0).b (bath_profile (P 0).sk hi) (P 0).mesh fine
  have hn : 0 ≤ ρ := mul_nonneg b.e0 b.b0
  have l : 0 < 1-ρ := sub_pos.mpr fine
  have w := (tendsto_const_mul_atTop_of_pos l).mpr (past k)
  refine squeeze_zero (fun a => ?_) (fun a => ?_)
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp w))
  · apply pow_nonneg
    unfold rate
    rw [g a,f a,m a]
    exact add_nonneg (sub_nonneg.mpr (P a).dt.2) (mul_nonneg (P a).dt.1 hn)
  · change rate (P a) ^ t a k ≤ Real.exp (-((1-ρ)*((t a k:ℝ)*(P a).d)))
    rw [show -((1-ρ)*((t a k:ℝ)*(P a).d)) = (t a k:ℝ) * (-(1-ρ)*(P a).d) by ring,
      Real.exp_nat_mul]
    unfold rate
    rw [g a,f a,m a]
    exact pow_le_pow_left₀ (add_nonneg (sub_nonneg.mpr (P a).dt.2) (mul_nonneg (P a).dt.1 hn))
      (le_trans (by change 1-(P a).d+(P a).d*ρ ≤ -(1-ρ)*(P a).d + 1; exact le_of_eq (by ring))
        (Real.add_one_le_exp _)) _

end Marked
end
end

#print Marked.Family
#check Marked.gap_probability
#print axioms Marked.gap_probability
#check Marked.gap_positive
#print axioms Marked.gap_positive
#check Marked.centered_gap
#print axioms Marked.centered_gap
#check Marked.timed_coefficient
#print axioms Marked.timed_coefficient
#check Marked.timed_congr
#print axioms Marked.timed_congr
#check Marked.average_prefix
#print axioms Marked.average_prefix
#check Marked.average_signed
#print axioms Marked.average_signed
#check Marked.segment_bound
#print axioms Marked.segment_bound
#check Marked.rate_interval
#print axioms Marked.rate_interval
#check Marked.force_contract
#print axioms Marked.force_contract
#check Marked.drift_contract
#print axioms Marked.drift_contract
#check Marked.coupled_state
#print axioms Marked.coupled_state
#check Marked.coupled_link
#print axioms Marked.coupled_link
#check Marked.bounded_products
#print axioms Marked.bounded_products
#check Marked.product_difference
#print axioms Marked.product_difference
#check Marked.observable_integrable
#print axioms Marked.observable_integrable
#check Marked.coupled_blocks
#print axioms Marked.coupled_blocks
#check Marked.op_ok
#print axioms Marked.op_ok
#check Marked.coefficient_zero
#print axioms Marked.coefficient_zero
#check Marked.gibbs_residual
#print axioms Marked.gibbs_residual
#check Marked.start_irrelevant
#print axioms Marked.start_irrelevant
#check Marked.averaged_cut
#print axioms Marked.averaged_cut
#check Marked.inner_integrable
#print axioms Marked.inner_integrable
#check Marked.inner_sub
#print axioms Marked.inner_sub
#check Marked.inner_comm
#print axioms Marked.inner_comm
#check Marked.balanced_sub
#print axioms Marked.balanced_sub
#check Marked.balanced_mark
#print axioms Marked.balanced_mark
#check Marked.inner_one
#print axioms Marked.inner_one
#check Marked.balanced_constant
#print axioms Marked.balanced_constant
#check Marked.action_bound
#print axioms Marked.action_bound
#check Marked.action_int
#print axioms Marked.action_int
#check Marked.weak_average
#print axioms Marked.weak_average
#check Marked.averaged_pos
#print axioms Marked.averaged_pos
#check Marked.averaged_one
#print axioms Marked.averaged_one
#check Marked.averaged_invariant
#print axioms Marked.averaged_invariant
#check Marked.reverse_prefix
#print axioms Marked.reverse_prefix
#check Marked.laplace_signed
#print axioms Marked.laplace_signed
#check Marked.proper_difference
#print axioms Marked.proper_difference
#check Marked.exact_discrepancy
#print axioms Marked.exact_discrepancy
#check Marked.op_balanced
#print axioms Marked.op_balanced
#check Marked.scheme_probability
#print axioms Marked.scheme_probability
#check Marked.posterior_cut
#print axioms Marked.posterior_cut
#check Marked.receding_start
#print axioms Marked.receding_start
