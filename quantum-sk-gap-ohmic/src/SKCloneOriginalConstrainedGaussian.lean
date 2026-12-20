module
public import SKCloneGroupCovariance
public import SKWickCompare
public import SKOriginalWick

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

section Gaussian
variable {P I J : Type} [MeasurableSpace P] [Fintype I] [Fintype J]
    {μ : Measure P} [IsProbabilityMeasure μ]

def cloneGaussianCov (F : I→P→ℝ) (x y : P) : ℝ := ∑ i,F i x*F i y

def cloneRawValue (μ : Measure P) (b : P→ℝ) (F : I→P→ℝ) : ℝ := gValue μ b F 1 0

def cloneHalfSelf (F : I→P→ℝ) (x : P) := cloneGaussianCov F x x/2

theorem clone_half_self_tame {F : I→P→ℝ} (hF : ∀ i,Tame (F i)) :
    Tame (cloneHalfSelf F) := by
  have h : Tame (fun x=>cloneGaussianCov F x x) := tame_sum fun i=>tame_mul (hF i) (hF i)
  change Tame (fun p=>cloneGaussianCov F p p/2)
  simp_rw [div_eq_mul_inv]
  exact tame_mul h (tame_const ((2:ℝ)⁻¹))

set_option linter.unusedSectionVars false in
theorem clone_gaussian_unwick (b : P→ℝ) (F : I→P→ℝ) (g : I→ℝ) (x : P) :
    gScore (fun x=>b x+cloneHalfSelf F x) F 1 (renorm 1) g x =
      gScore b F 1 0 g x := by
  simp only [gScore,cloneHalfSelf,cloneGaussianCov,Pi.one_apply,one_mul,
    Pi.zero_apply,zero_mul,add_zero,renorm,one_pow]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem clone_raw_wick (μ : Measure P) (b : P→ℝ) (F : I→P→ℝ) :
    cloneRawValue μ b F = wickValue μ (fun x=>b x+cloneHalfSelf F x) F := by
  unfold cloneRawValue wickValue gValue
  apply integral_congr_ae
  filter_upwards with g
  unfold gLog expoZ
  simp only [clone_gaussian_unwick]

/-- Converts the exact ordered covariance comparison with a
    bounded *difference* of diagonal covariances into the bound
    for unrenormalized constrained Gaussian partition functions,
    while retaining the restricted test as the same additive mark. -/
theorem clone_raw_gaussian_compare {b : P→ℝ} {F : I→P→ℝ} {G : J→P→ℝ}
    (hb : Tame b) (hF : ∀ i,Tame (F i)) (hG : ∀ i,Tame (G i)) {δ : ℝ}
    (hCov : ∀ x y,cloneGaussianCov G x y≤cloneGaussianCov F x y)
    (hDiag : ∀ x,cloneGaussianCov F x x-cloneGaussianCov G x x≤2*δ) :
    cloneRawValue μ b F≤cloneRawValue μ b G+δ := by
  let L : P→ℝ := fun p=>b p+cloneHalfSelf F p
  have hL : Tame L := tame_add hb (clone_half_self_tame hF)
  rw [clone_raw_wick μ b F]
  refine (wick_compare hL hF hG hCov).trans ?_
  unfold wickValue cloneRawValue gValue
  have es : (∫ g,gLog μ b G 1 0 g ∂white J)+δ =
      ∫ g,(gLog μ b G 1 0 g+δ) ∂white J := by
    rw [integral_add (g_log_int hb hG 1 0) (integrable_const δ),integral_const,probReal_univ,one_smul]
  rw [es]
  refine integral_mono (g_log_int hL hG 1 (renorm 1))
    ((g_log_int hb hG 1 0).add (integrable_const δ)) fun g=>?_
  have hscore (p : P) :
      gScore L G 1 (renorm 1) g p≤gScore b G 1 0 g p+δ := by
    rw [← clone_gaussian_unwick b G g p]
    unfold gScore L
    have e := hDiag p
    unfold cloneHalfSelf at *
    linarith only [e]
  have ht := score_tame hL hG 1 (renorm 1) g
  have hu := score_tame hb hG 1 0 g
  unfold gLog
  calc
    _ ≤ Real.log (Real.exp δ * expoZ μ (gScore b G 1 0 g)) := by
      apply Real.log_le_log (expo_pos ht)
      unfold expoZ
      rw [← integral_const_mul]
      refine integral_mono (tame_int (tame_exp ht)) ((tame_int (tame_exp hu)).const_mul _) fun p=>?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr ((hscore p).trans_eq (add_comm ..))
    _ = _ := by
      rw [Real.log_mul (Real.exp_pos _).ne' (expo_pos hu).ne',Real.log_exp,add_comm]

end Gaussian

section Original
variable {n : ℕ} {R L I J : Type} [Fintype R] [Fintype I] [Fintype J]
variable {P : Type} [MeasurableSpace P]

def cloneActualGroupLoad (β : ℝ) (spin : P→R→History n) (leaf : P→L)
    (Y : J→L→ℝ) : (Bond n ⊕ J)→P→ℝ :=
  Sum.elim (fun e p=>∑ a,clockCoeff β (spin p a) e) (fun j p=>Y j (leaf p))

theorem clone_original_group_coeff_cov (hn : 0<n) (β : ℝ) (x y : R→History n) :
    (∑ e,(∑ a,clockCoeff β (x a) e)*(∑ a,clockCoeff β (y a) e)) =
      (n:ℝ)*cloneGroupXi β (cloneCrossBlocks β x y) := by
  have e := clone_group_cov_original hn β x y
  simpa only [clone_group_linear_coeff,linear_cov] using e

/-- Exact finite Gaussian interpolation inequality for the
    original d-replica restricted partition. Every p in the
    parameter space is a genuine physical history group; the
    hrestrict premise is the *definition* of its support
    constraint, not a pressure or spin-law hypothesis.
    The two covariance premises state the finite realized tree
    loads, not their price. No continuum cascade is assumed. -/
theorem clone_original_constrained_gaussian {μ : Measure P} [IsProbabilityMeasure μ]
    (hn : 0<n) (β ε : ℝ) (hε : 0≤ε) (D : L→L→R×R→Kern)
    (spin : P→R→History n) (leaf : P→L) (Y : J→L→ℝ) (G : I→P→ℝ) (b : P→ℝ)
    (hm : Measurable spin) (hY : ∀ j,Tame (fun x=>Y j (leaf x)))
    (hG : ∀ i,Tame (G i)) (hb : Tame b)
    (hComp : ∀ x y,(∑ j,Y j (leaf x)*Y j (leaf y)) =
      (n:ℝ)*cloneGroupXi β (D (leaf x) (leaf y)))
    (hSite : ∀ x y,cloneGaussianCov G x y =
      (n:ℝ)*β^2* ∑ ab,inner ℝ (D (leaf x) (leaf y) ab) (cloneCrossBlocks β (spin x) (spin y) ab))
    (hrestrict : ∀ x ab,‖cloneCrossBlocks β (spin x) (spin x) ab-D (leaf x) (leaf x) ab‖≤ε) :
    cloneRawValue μ b (cloneActualGroupLoad β spin leaf Y) ≤ cloneRawValue μ b G +
      (n:ℝ)*β^2*(Fintype.card R:ℝ)^2*ε^2/4 := by
  let F := cloneActualGroupLoad β spin leaf Y
  have hF (j : Bond n ⊕ J) : Tame (F j) := by
    rcases j with e|j
    · change Tame (fun p : P=>∑ a : R,siteLoad β e (spin p a))
      apply tame_sum
      intro a
      exact pair_tame (f:=siteLoad β e) (r:=fun p : P=>spin p a) (site_tame β e)
        ((measurable_pi_apply a).comp hm)
    · exact hY j
  have hd (x y : P) : cloneGaussianCov F x y-cloneGaussianCov G x y =
      (n:ℝ)*cloneGroupXi β (cloneCrossBlocks β (spin x) (spin y)-D (leaf x) (leaf y)) := by
    have e := clone_group_covariance_completed hn β (spin x) (spin y) (D (leaf x) (leaf y))
    rw [clone_group_cov_original hn,mul_comm (n:ℝ),mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at e
    unfold cloneGaussianCov F cloneActualGroupLoad
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr]
    rw [clone_original_group_coeff_cov hn,hComp]
    change (n:ℝ)*cloneGroupXi β (cloneCrossBlocks β (spin x) (spin y)) +
      (n:ℝ)*cloneGroupXi β (D (leaf x) (leaf y)) - cloneGaussianCov G x y = _
    rw [hSite]
    calc
      _ = (n:ℝ)*(cloneGroupXi β (cloneCrossBlocks β (spin x) (spin y)) +
        cloneGroupXi β (D (leaf x) (leaf y)) -
          β^2*∑ ab,inner ℝ (D (leaf x) (leaf y) ab) (cloneCrossBlocks β (spin x) (spin y) ab)) := by
        ring
      _ = _ := by rw [e]
  apply clone_raw_gaussian_compare hb hF hG
  · intro x y
    apply sub_nonneg.mp
    rw [hd]
    exact mul_nonneg (Nat.cast_nonneg _) (clone_group_two_sample_nonnegative β ..)
  · intro x
    rw [hd]
    have e := clone_group_self_cap β ε hε (D (leaf x) (leaf x)) (spin x) (hrestrict x)
    have q := mul_le_mul_of_nonneg_left e (show 0≤(n:ℝ) by positivity)
    nlinarith only [q]

end Original
end SK
end
end
#print axioms SK.clone_raw_gaussian_compare
#print axioms SK.clone_original_constrained_gaussian
