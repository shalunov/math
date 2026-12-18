module

public import FrozenSectorEnergy
public import Paper3.RestrictedCenter

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical Topology
namespace Paper3.FrozenShort
open Paper3.Lap Paper3.Cut Paper3.Thermo Paper3.Interp
variable {n p : ℕ}

def zeroJumpPath (x : Paper3.Spin n) : Paper3.Paths n := fun i=>atom (x i)

theorem zeroJumpPath_state (x : Paper3.Spin n) (t : ℝ) :
    Paper3.state (zeroJumpPath x) t=x := by
  funext i
  simp [Paper3.state,zeroJumpPath,atom,Paper3.value]

theorem zeroJumpPath_in_crop (hn : 0<n) (p : ℕ) {L d e : ℝ} (hL : 0<L) (hd : 0≤d) (he : 0≤e)
    (x : Paper3.Spin n) : zeroJumpPath x ∈ Paper3.OpenGlue.warmFeatureCrop p L d e := by
  have ha : active (zeroJumpPath x)=0 := by simp [active,zeroJumpPath,atom]
  have hF : Paper3.OpenGlue.bareFeatureMean p L (zeroJumpPath x) = FrozenUpper.physical_feature p x := by
    unfold Paper3.OpenGlue.bareFeatureMean
    simp_rw [zeroJumpPath_state]
    rw [integral_const]
    change L⁻¹ • (Paper3.UnfrozenUpper.clockMeasure L).real univ • _ = _
    rw [Paper3.UnfrozenUpper.clock_length hL.le,smul_smul,inv_mul_cancel₀ hL.ne',one_smul]
  have hN := FrozenUpper.feature_unit hn p x
  change (active (zeroJumpPath x):ℝ)≤(n:ℝ)*d ∧ 1-‖Paper3.OpenGlue.bareFeatureMean p L (zeroJumpPath x)‖^2≤e
  rw [ha,hF,hN]
  exact ⟨by simpa using mul_nonneg (Nat.cast_nonneg n) hd,by simpa using he⟩

theorem zeroJumpPath_mass {L Γ : ℝ} (hL : 0<L) (hΓ : 0≤Γ) (x : Paper3.Spin n) :
    (Paper3.bareN n L Γ).real {zeroJumpPath x}=(1/2:ℝ)^n := by
  letI := bare_fin hL.le hΓ
  have he : ({zeroJumpPath x} : Set (Paper3.Paths n)) =
      (univ : Set (Fin n)).pi (fun i=>{atom (x i)}) := by
    ext w
    simp only [Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,true_implies,funext_iff,zeroJumpPath]
  rw [he,Measure.real_def,Paper3.bareN,Measure.pi_pi]
  simp [static_wei hL,ENNReal.toReal_pow]

theorem zeroJumpPath_action (g : Paper3.Couplings n p) {L : ℝ} (hL : 0≤L) (x : Paper3.Spin n) :
    Paper3.action L g (zeroJumpPath x)=L*Paper3.U g x := by
  unfold Paper3.action
  simp_rw [zeroJumpPath_state]
  rw [integral_const,smul_eq_mul]
  change (Paper3.UnfrozenUpper.clockMeasure L).real univ * _ = _
  rw [Paper3.UnfrozenUpper.clock_length hL]

/-- One original no-jump atom is enough. The logarithm is integrable by the
    exact finite-Gaussian action bound, and the log pressure is uniformly
    bounded below by −log 2 using the centered potential of that atom. -/
theorem crop_log_controls (hn : 0<n) {L Γ : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (E : Set (Paper3.Paths n)) (hE : MeasurableSet E)
    (x : Paper3.Spin n) (hx : zeroJumpPath x∈E) :
    (∀ g : Paper3.Couplings n p, 0<piece L Γ g E) ∧
    Integrable (fun g : Paper3.Couplings n p=>Real.log (piece L Γ g E)) (Paper3.disorder n p) ∧
    -Real.log 2≤restricted n p L Γ E ∧ restricted n p L Γ E≤Paper3.pressure n p L Γ := by
  letI := bare_fin hL.le hΓ
  letI : IsFiniteMeasure (Paper3.bareN n L Γ) := by unfold Paper3.bareN; infer_instance
  let μ := (Paper3.bareN n L Γ).restrict E
  haveI : IsFiniteMeasure μ := by unfold μ Paper3.bareN;infer_instance
  have hm : 0<μ.real univ := by
    have hm' : (Paper3.bareN n L Γ).real {zeroJumpPath x}≤(Paper3.bareN n L Γ).real E :=
      measureReal_mono (singleton_subset_iff.mpr hx) (measure_ne_top _ _)
    rw [zeroJumpPath_mass hL hΓ] at hm'
    have h0 : 0<(1/2:ℝ)^n := by positivity
    apply h0.trans_le
    simpa [μ,Measure.real_def,Measure.restrict_apply_univ] using hm'
  have hpos (g : Paper3.Couplings n p) : 0<piece L Γ g E := trace_positive μ hm g hL.le
  have hi : Integrable (fun g : Paper3.Couplings n p=>Real.log (piece L Γ g E)) (Paper3.disorder n p) :=
    logTrace_int μ hm p hL.le
  have hlow (g : Paper3.Couplings n p) :
      (n:ℝ)*(-Real.log 2)+L*Paper3.U g x ≤ Real.log (piece L Γ g E) := by
    have h1 : (1/2:ℝ)^n*Real.exp (L*Paper3.U g x) ≤ piece L Γ g E := by
      have hh := setIntegral_mono_set (Paper3.reward_integrable g hL.le hΓ).integrableOn
        (ae_of_all _ (fun _ => (Real.exp_pos _).le))
        (ae_of_all _ (singleton_subset_iff.mpr hx) :
          ∀ᵐ w ∂Paper3.bareN n L Γ, w ∈ {zeroJumpPath x} → w∈E)
      change (∫ w in ({zeroJumpPath x} : Set (Paper3.Paths n)), Real.exp (Paper3.action L g w) ∂Paper3.bareN n L Γ) ≤ piece L Γ g E at hh
      rw [integral_singleton,zeroJumpPath_mass hL hΓ,smul_eq_mul,zeroJumpPath_action g hL.le] at hh
      exact hh
    have ha := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp,
      one_div,Real.log_inv] at ha
    exact ha
  have hu (g : Paper3.Couplings n p) : Real.log (piece L Γ g E)≤Real.log (Paper3.Z L Γ g) := by
    apply Real.log_le_log (hpos g)
    rw [Paper3.feynman_kac g hL.le hΓ]
    unfold piece
    exact setIntegral_le_integral (Paper3.reward_integrable g hL.le hΓ)
      (ae_of_all _ (fun _ => (Real.exp_pos _).le))
  refine ⟨hpos,hi,?_,?_⟩
  · have hb := integral_mono ((integrable_const ((n:ℝ)*(-Real.log 2))).add
      ((Paper3.U_integrable (p:=p) x).const_mul L)) hi hlow
    change (∫ g : Paper3.Couplings n p, (n:ℝ)*(-Real.log 2)+L*Paper3.U g x ∂Paper3.disorder n p) ≤ _ at hb
    rw [integral_add (integrable_const _) ((Paper3.U_integrable (p:=p) x).const_mul L),
      integral_const,probReal_univ,one_smul,integral_const_mul,Paper3.potential_mean,mul_zero,add_zero] at hb
    exact (le_div_iff₀ (by exact_mod_cast hn)).mpr (by simpa [mul_comm] using hb)
  · exact div_le_div_of_nonneg_right (integral_mono hi (log_integrable n p L Γ) hu) (Nat.cast_nonneg n)

theorem warm_crop_log_controls (hn : 0<n) {L Γ : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    {d e : ℝ} (hd : 0≤d) (he : 0≤e) :
    let E := Paper3.OpenGlue.warmFeatureCrop (n:=n) p L d e
    (∀ g : Paper3.Couplings n p, 0<piece L Γ g E) ∧
    Integrable (fun g : Paper3.Couplings n p=>Real.log (piece L Γ g E)) (Paper3.disorder n p) ∧
    -Real.log 2≤restricted n p L Γ E ∧ restricted n p L Γ E≤Paper3.pressure n p L Γ :=
  crop_log_controls hn hL hΓ _ (Paper3.OpenGlue.warmFeatureCrop_meas p L d e)
    (fun _=>true) (zeroJumpPath_in_crop hn p hL hd he _)

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.warm_crop_log_controls
