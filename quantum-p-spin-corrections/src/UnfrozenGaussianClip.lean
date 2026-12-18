module

public import UnfrozenClockMoment

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
namespace Paper3.UnfrozenLower
variable {n p : ℕ}

def oneActionVar (p : ℕ) (L : ℝ) (w : Paths n) := actionCov p L w w
def clipWeight (L δ : ℝ) (w : Paths n) (g : Couplings n p) : ℝ :=
  if action L g w ≤ oneActionVar p L w + (n:ℝ)*δ
  then Real.exp (action L g w - oneActionVar p L w/2)
  else 0
def uncroppedWeight (L : ℝ) (w : Paths n) (g : Couplings n p) : ℝ :=
  Real.exp (action L g w - oneActionVar p L w/2)
def pairVar (p : ℕ) (L : ℝ) (w v : Paths n) : ℝ :=
  (oneActionVar p L w+oneActionVar p L v)/n
def pairCov (p : ℕ) (L : ℝ) (w v : Paths n) : ℝ := actionCov p L w v/n

theorem action_g_meas (L : ℝ) (w : Paths n) :
    Measurable (fun g : Couplings n p => action L g w) := by
  simp_rw [action_linear]
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _

theorem clipWeight_meas (L δ : ℝ) (w : Paths n) :
    Measurable (clipWeight (p:=p) L δ w) :=
  Measurable.ite (measurableSet_le (action_g_meas L w) measurable_const)
    ((action_g_meas L w).sub_const _).exp measurable_const

theorem clipWeight_bounds (L δ : ℝ) (w : Paths n) (g : Couplings n p) :
    0 ≤ clipWeight L δ w g ∧
    clipWeight L δ w g ≤ Real.exp (oneActionVar p L w / 2 + n*δ) := by
  unfold clipWeight
  split
  next h => exact ⟨Real.exp_nonneg _,Real.exp_le_exp.mpr (by linarith)⟩
  next _ => exact ⟨le_rfl,Real.exp_nonneg _⟩

theorem clipWeight_int (L δ : ℝ) (w : Paths n) :
    Integrable (clipWeight (p:=p) L δ w) (disorder n p) := by
  refine Integrable.of_bound (clipWeight_meas L δ w).aestronglyMeasurable
    (Real.exp (oneActionVar p L w / 2 + n*δ)) (.of_forall fun g => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (clipWeight_bounds L δ w g).1]
  exact (clipWeight_bounds L δ w g).2

theorem clipPair_int (L δ : ℝ) (w v : Paths n) :
    Integrable (fun g : Couplings n p => clipWeight L δ w g * clipWeight L δ v g) (disorder n p) := by
  apply Integrable.of_bound ((clipWeight_meas L δ w).mul (clipWeight_meas L δ v)).aestronglyMeasurable
    (Real.exp (oneActionVar p L w/2+n*δ)*Real.exp (oneActionVar p L v/2+n*δ))
  apply Eventually.of_forall
  intro g
  change ‖clipWeight L δ w g * clipWeight L δ v g‖ ≤ _
  obtain ⟨hw0,hw⟩ := clipWeight_bounds L δ w g
  obtain ⟨hv0,hv⟩ := clipWeight_bounds L δ v g
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw0 hv0)]
  exact mul_le_mul hw hv hv0 (Real.exp_nonneg _)

/-- Joint tilted cutoff bound from the actual Gaussian covariance MGF;
    lambda is a deterministic nonnegative Chernoff parameter. -/
theorem clipPair_chernoff (L δ : ℝ) (w v : Paths n) (s : ℝ) (hs : 0 ≤ s) :
    (∫ g : Couplings n p, clipWeight L δ w g * clipWeight L δ v g ∂disorder n p) ≤
    Real.exp (((1-s)^2)*(oneActionVar p L w+oneActionVar p L v+2*actionCov p L w v)/2
      -(oneActionVar p L w+oneActionVar p L v)/2+s*(oneActionVar p L w+oneActionVar p L v+2*n*δ)) := by
  let A := oneActionVar p L w + oneActionVar p L v
  let B := s*(A+2*n*δ)-A/2
  let f := fun g : Couplings n p => Real.exp ((1-s)*action L g w + (1-s)*action L g v)
  have hm := replica_mgf p L (1-s) (1-s) w v
  have hi : Integrable f (disorder n p) := Integrable.of_integral_ne_zero (hm.trans_ne (Real.exp_pos _).ne')
  have hpoint (g : Couplings n p) : clipWeight L δ w g * clipWeight L δ v g ≤ Real.exp B * f g := by
    unfold clipWeight
    split
    next hw =>
      split
      next hv =>
        unfold f
        rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
        dsimp [B,A]
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add hw hv) hs]
      next _ => rw [mul_zero]; exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    next _ => rw [zero_mul]; exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  refine (integral_mono (clipPair_int L δ w v) (hi.const_mul _) hpoint).trans_eq ?_
  rw [integral_const_mul]
  change Real.exp B * (∫ g, f g ∂disorder n p) = _
  rw [show (∫ g, f g ∂disorder n p) = _ from hm,← Real.exp_add]
  congr 1
  dsimp [A,B,oneActionVar]
  ring

/-- Exact clipping profile used by the source. The u≤0 branch needs no cutoff. -/
theorem clipPair_profile (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L) (δ : ℝ) (w v : Paths n) :
    (∫ g : Couplings n p, clipWeight L δ w g * clipWeight L δ v g ∂disorder n p) ≤
    if pairCov p L w v ≤ 0 then 1 else
      Real.exp ((n:ℝ) * High.clip (pairVar p L w v) (pairCov p L w v) δ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let u := pairCov p L w v
  let V := pairVar p L w v
  have hu : (n:ℝ)*u = actionCov p L w v := by dsimp [u,pairCov]; field_simp
  have hV : (n:ℝ)*V = oneActionVar p L w+oneActionVar p L v := by dsimp [V,pairVar]; field_simp
  have hV0 : 0 ≤ V := div_nonneg (add_nonneg (cov_bounds p hL w).1
      (cov_bounds p hL v).1) hn'.le
  change _ ≤ if u ≤ 0 then 1 else Real.exp ((n:ℝ)*High.clip V u δ)
  split
  next h =>
    refine (clipPair_chernoff L δ w v 0 le_rfl).trans ?_
    apply Real.exp_le_one_iff.mpr
    rw [← hV,← hu]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hn'.le h]
  next h =>
    have hpos : 0 < V+2*u := by linarith [lt_of_not_ge h]
    let s := 2 * max (u-δ) 0/(V+2*u)
    have hs : 0 ≤ s := div_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) hpos.le
    refine (clipPair_chernoff L δ w v s hs).trans_eq ?_
    congr 1
    rw [← hV,← hu]
    unfold High.clip s
    rcases le_total (u-δ) 0 with h'|h'
    · rw [max_eq_right h']; field_simp; ring
    · rw [max_eq_left h']; field_simp; ring


theorem physical_conditional_bound (hn : 0 < n) {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ)
    (u v : Fin n → Clocks) (b : Spin n)
    (hu : ∀ i, (u i).1 ≤ 1) (hv : ∀ i, (v i).1 ≤ 1)
    (hguard : ∀ r ∈ Icc (0:ℝ) 1, ∀ k, 0 ≤ k → k ≤ L^2*r^p/2 →
      High.cap L k δ ≤ High.rate r) :
    (∫ c, (∫ g : Couplings n p, clipWeight L δ (pack u b) g *
      clipWeight L δ (pack v c) g ∂disorder n p) ∂fairVector n) ≤
      ((n:ℝ)+1)*(2*(n:ℝ)+1)^2 := by
  refine clipped_conditional_moment hn u v b hL hδ
    (fun c => pairVar p L (pack u b) (pack v c))
    (fun c => pairCov p L (pack u b) (pack v c)) ?_ ?_ hguard _ ?_
  · intro c
    obtain ⟨hv₀,hv₁⟩ := cov_bounds p hL.le (pack v c)
    obtain ⟨hw₀,hw₁⟩ := cov_bounds p hL.le (pack u b)
    constructor
    · exact div_nonneg (add_nonneg hw₀ hv₀) (by positivity)
    · unfold pairVar oneActionVar
      rw [div_le_iff₀ (show (0:ℝ)<n by positivity)]
      linarith
  · intro c
    exact covariance_peak_bound hn u v b c hu hv hL.le
  · intro c
    exact clipPair_profile hn hL.le δ (pack u b) (pack v c)

theorem raw_weight_mean (L : ℝ) (w : Paths n) :
    (∫ g : Couplings n p, uncroppedWeight L w g ∂disorder n p) = 1 := by
  unfold uncroppedWeight
  simp_rw [sub_eq_add_neg, Real.exp_add, integral_mul_const, cov_half]
  unfold oneActionVar
  rw [← Real.exp_add]
  simp

theorem clipped_weight_mean_lower {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ)
    (w : Paths n) :
    1 - Real.exp (-(n:ℝ)*δ^2/L^2) ≤
      (∫ g : Couplings n p, clipWeight L δ w g ∂disorder n p) := by
  let v := oneActionVar p L w
  let c := 2*δ/L^2
  have hc : 0 ≤ c := by unfold c; positivity
  let f := fun g : Couplings n p => Real.exp ((1+c)*action L g w)
  let a := -v/2-c*(v+n*δ)
  have hm : (∫ g, f g ∂disorder n p) = Real.exp ((1+c)^2*v/2) := by
    have hh := replica_mgf p L (1+c) 0 w w
    simpa [f,v,oneActionVar] using hh
  have hi : Integrable f (disorder n p) := Integrable.of_integral_ne_zero (hm.trans_ne (Real.exp_pos _).ne')
  have hj : Integrable (uncroppedWeight (p:=p) L w) (disorder n p) :=
    Integrable.of_integral_ne_zero ((raw_weight_mean (p:=p) L w).trans_ne one_ne_zero)
  have hk := integral_mono (hj.sub (clipWeight_int L δ w)) (hi.const_mul (Real.exp a)) (fun g => by
    change uncroppedWeight L w g - clipWeight L δ w g ≤ Real.exp a * f g
    unfold clipWeight uncroppedWeight
    split
    next _ => rw [sub_self]; exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    next h =>
      rw [sub_zero]
      unfold f
      rw [← Real.exp_add,Real.exp_le_exp]
      dsimp [a, v]
      nlinarith [mul_nonneg hc (sub_nonneg.mpr (lt_of_not_ge h).le)])
  simp only [Pi.sub_apply] at hk
  rw [integral_sub hj (clipWeight_int L δ w),raw_weight_mean,integral_const_mul,hm,← Real.exp_add] at hk
  have hbound : a+(1+c)^2*v/2 ≤ -(n:ℝ)*δ^2/L^2 := by
    have hv := (cov_bounds p hL.le w).2
    change v/2 ≤ (n:ℝ)/4*L^2 at hv
    have hb := mul_le_mul_of_nonneg_left hv (sq_nonneg c)
    have he : c^2*((n:ℝ)/4*L^2)-c*(n*δ) = -(n:ℝ)*δ^2/L^2 := by
      dsimp [c]
      field_simp
      ring
    rw [← he]
    dsimp [a]
    nlinarith
  exact sub_le_comm.mp (hk.trans (Real.exp_le_exp.mpr hbound))

#print axioms physical_conditional_bound
#print axioms clipped_weight_mean_lower

#print axioms clipPair_chernoff
#print axioms clipPair_profile
end Paper3.UnfrozenLower
