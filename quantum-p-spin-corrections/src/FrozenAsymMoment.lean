module

public import UnfrozenLawCore
public import MomentLimit

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Paper3.FrozenShort
open Paper3.UnfrozenUpper

def asymMoment (L Γ p lam : ℝ) (B : Set ℝ) : ℝ :=
  let C := Icc (0:ℝ) L \ B
  ∫ w, Real.exp (-p*minorOcc L C w*(lam-minorOcc L C w)) ∂Paper3.bare L Γ

theorem minorOcc_meas (L : ℝ) (C : Set ℝ) :
    Measurable (minorOcc L C) := (mbit_meas L).stronglyMeasurable.integral_prod_right'.measurable

theorem minorOcc_half {L : ℝ} {C : Set ℝ} (hL : 0≤L) (hCL : C ⊆ Icc 0 L) (w : Paper3.Loop) :
    0 ≤ minorOcc L C w ∧ minorOcc L C w ≤ L/2 := by
  have hi : IntegrableOn (mbit L w) (Icc 0 L) := by
    exact integrable_bit_general ((mbit_meas L).comp (f := fun t : ℝ => (w, t)) (measurable_const.prodMk measurable_id))
      (mbit_bounds L w)
  refine ⟨integral_nonneg (fun t => (mbit_bounds L w t).1),?_⟩
  have hm : minorOcc L C w ≤ minorOcc L (Icc 0 L) w :=
    setIntegral_mono_set hi (ae_of_all _ (fun t => (mbit_bounds L w t).1)) (ae_of_all _ hCL)
  rw [minorOcc_full] at hm
  have hb := occFold_bounds (L:=L) (C:=Icc 0 L) (fun _ h => h) w
  change 0 ≤ occFold (Icc 0 L) w ∧ occFold (Icc 0 L) w ≤ volume.real (Icc 0 L)/2 at hb
  have he : volume.real (Icc (0:ℝ) L) = L := by
    simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal hL]
  have hh := hb.2
  rw [he] at hh
  exact hm.trans hh

theorem asymMoment_int {L Γ p lam : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) (hp : 0≤p)
    (hlam : L/2≤lam) (B : Set ℝ) :
    Integrable (fun w => Real.exp (-p*minorOcc L (Icc 0 L\B) w*
      (lam-minorOcc L (Icc 0 L\B) w))) (Paper3.bare L Γ) := by
  have hfin : IsFiniteMeasure (Paper3.bare L Γ) :=
    ⟨by rw [Paper3.bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  let C := Icc (0:ℝ) L \ B
  change Integrable (fun w => Real.exp (-p*minorOcc L C w*(lam-minorOcc L C w))) (Paper3.bare L Γ)
  apply Integrable.of_bound (((measurable_const.mul (minorOcc_meas L C)).mul
    (measurable_const.sub (minorOcc_meas L C))).exp.aestronglyMeasurable) 1
  apply ae_of_all
  intro w
  change ‖Real.exp (-p*minorOcc L C w*(lam-minorOcc L C w))‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  have h := minorOcc_half hL (C:=C) (L:=L) sdiff_subset w
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) h.1)
      (sub_nonneg.mpr (h.2.trans hlam))

theorem symMoment_int {L Γ gamma : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) (hγ : 0≤gamma) (B : Set ℝ) :
    let C := Icc (0:ℝ) L \ B
    Integrable (fun w => Real.exp (-gamma*occFold C w*(volume.real C-occFold C w))) (Paper3.bare L Γ) := by
  have hfin : IsFiniteMeasure (Paper3.bare L Γ) :=
    ⟨by rw [Paper3.bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  let C := Icc (0:ℝ) L \ B
  let ell := volume.real C
  have hm : Measurable (occFold C) :=
    (Paper3.UnfrozenUpper.occ_meas C false).min (Paper3.UnfrozenUpper.occ_meas C true)
  change Integrable (fun w => Real.exp (-gamma*occFold C w*(ell-occFold C w))) (Paper3.bare L Γ)
  apply Integrable.of_bound ((measurable_const.mul hm).mul (measurable_const.sub hm)).exp.aestronglyMeasurable 1
  apply ae_of_all
  intro w
  change ‖Real.exp (-gamma*occFold C w*(ell-occFold C w))‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  have h := occFold_bounds (C:=C) (L:=L) sdiff_subset w
  have hd : 0≤ell-occFold C w := by
    dsimp [ell]
    linarith [h.2,show 0≤volume.real C from measureReal_nonneg]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) h.1) hd

theorem static_reward_lower {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ)
    {f : Paper3.Loop → ℝ} (hi : Integrable f (Paper3.bare L Γ)) (hf : ∀ w, 0≤f w)
    (hs : ∀ w ∈ staticLoops, f w=1) :
    1 ≤ ∫ w, f w ∂Paper3.bare L Γ := by
  have hfin : IsFiniteMeasure (Paper3.bare L Γ) :=
    ⟨by rw [Paper3.bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have he : (∫ w in staticLoops, f w ∂Paper3.bare L Γ) = 1 := by
    rw [setIntegral_congr_fun staticLoops_meas hs,integral_const,smul_eq_mul,mul_one,measureReal_def,
      Measure.restrict_apply_univ,staticLoops_mass hL]
    simp
  rw [← he]
  exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ hf) hi

theorem symMoment_lower {L Γ gamma : ℝ} (hL : 0<L) (hΓ : 0≤Γ) (hγ : 0≤gamma) (B : Set ℝ) :
    1 ≤ occMoment L Γ gamma B := by
  let C := Icc (0:ℝ) L \ B
  change 1 ≤ ∫ w, Real.exp (-gamma*occFold C w*(volume.real C-occFold C w)) ∂Paper3.bare L Γ
  apply static_reward_lower hL.le hΓ (symMoment_int hL.le hΓ hγ B)
  · intro w
    exact (Real.exp_pos _).le
  · intro w hw
    have hm : minorOcc L C w = 0 := by
      unfold minorOcc
      simp_rw [static_mbit hL w hw]
      simp
    rw [mul_assoc,← minorOcc_compl_prod (L:=L) (C:=C) sdiff_subset w,hm]
    simp

theorem asymMoment_lower {L Γ p lam : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (hp : 0≤p) (hlam : L/2≤lam) (B : Set ℝ) :
    1 ≤ asymMoment L Γ p lam B := by
  apply static_reward_lower hL.le hΓ (asymMoment_int hL.le hΓ hp hlam B)
  · intro w
    exact (Real.exp_pos _).le
  · intro w hw
    have hm : minorOcc L (Icc 0 L\B) w = 0 := by
      unfold minorOcc
      simp_rw [static_mbit hL w hw]
      simp
    rw [hm]; simp

/-- Reuse the already checked symmetric cost moment, with an exponentially small tail.
    The comparison is on the actual fixed majority orientation, not on h_C folded by hand. -/
theorem asym_cost_moment_bound {L Γ p lam ap δ : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (hp : 0≤p) (hlam : L/2<lam) (ha : 0≤ap) (hd : 0<δ)
    (hsmall : ap*L+δ≤lam) (B : Set ℝ) :
    asymMoment L Γ p lam B ≤ occMoment L Γ (p*ap) B +
      Real.cosh (L*Γ)*Real.exp (-(p*(δ*(lam-L/2)))) := by
  let C := Icc (0:ℝ) L \ B
  let ell := volume.real C
  let e := Real.exp (-(p*(δ*(lam-L/2))))
  have he : ell≤L := by
    dsimp [ell,C]
    have h := measureReal_mono (μ:=volume) (Set.sdiff_subset (s:=Icc (0:ℝ) L) (t:=B)) (h₂:=measure_Icc_lt_top.ne)
    simpa [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal hL.le] using h
  have hfin : IsFiniteMeasure (Paper3.bare L Γ) :=
    ⟨by rw [Paper3.bare_mass hL.le hΓ]; exact ENNReal.ofReal_lt_top⟩
  unfold asymMoment occMoment
  have heer : Real.cosh (L*Γ) * e = ∫ _w : Paper3.Loop, e ∂Paper3.bare L Γ := by
    simp [integral_const,smul_eq_mul,measureReal_def,Paper3.bare_mass hL.le hΓ,
      ENNReal.toReal_ofReal (Real.cosh_pos _).le]
  change _ ≤ _ + Real.cosh (L*Γ)*e
  rw [heer,← integral_add (symMoment_int hL.le hΓ (mul_nonneg hp ha) B) (integrable_const _)]
  apply integral_mono (asymMoment_int hL.le hΓ hp hlam.le B)
    ((symMoment_int hL.le hΓ (mul_nonneg hp ha) B).add (integrable_const _))
  intro ω
  let x := minorOcc L C ω
  have hx : 0≤x ∧ x≤L/2 := minorOcc_half hL.le (C:=C) sdiff_subset ω
  have hprod := minorOcc_compl_prod (L:=L) (C:=C) sdiff_subset ω
  change Real.exp (-p*x*(lam-x)) ≤ Real.exp (-(p*ap)*occFold C ω*(ell-occFold C ω)) + e
  by_cases hh : x≤δ
  · have hc : ap*(ell-x)≤lam-x := by
      have hle := mul_le_mul_of_nonneg_left (show ell-x≤L by linarith [hx.1]) ha
      linarith
    have hp' := mul_le_mul_of_nonneg_right hc (mul_nonneg hp hx.1)
    have hv : Real.exp (-p*x*(lam-x)) ≤ Real.exp (-(p*ap)*occFold C ω*(ell-occFold C ω)) := by
      apply Real.exp_le_exp.mpr
      have hmul : -(p*ap)*occFold C ω*(ell-occFold C ω) = -(p*ap)*(x*(ell-x)) := by
        rw [mul_assoc]
        congr 1
        exact hprod.symm
      rw [hmul]
      nlinarith
    exact hv.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have hc : δ*(lam-L/2)≤x*(lam-x) := by
      apply mul_le_mul (le_of_not_ge hh) (by linarith [hx.2]) (by linarith) hx.1
    have hp' := mul_le_mul_of_nonneg_left hc hp
    have hv : Real.exp (-p*x*(lam-x)) ≤ e := by
      unfold e
      apply Real.exp_le_exp.mpr
      nlinarith
    exact hv.trans (le_add_of_nonneg_left (Real.exp_pos _).le)

theorem asym_cost_log_bound {L Γ p lam ap δ : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (hp : 0≤p) (hlam : L/2<lam) (ha : 0≤ap) (hd : 0<δ)
    (hsmall : ap*L+δ≤lam) (B : Set ℝ) :
    Real.log (asymMoment L Γ p lam B) ≤ Real.log (occMoment L Γ (p*ap) B) +
      Real.cosh (L*Γ)*Real.exp (-(p*(δ*(lam-L/2)))) := by
  let z := occMoment L Γ (p*ap) B
  let e := Real.cosh (L*Γ)*Real.exp (-(p*(δ*(lam-L/2))))
  have hz : 1≤z := symMoment_lower hL hΓ (mul_nonneg hp ha) B
  have hA : 1≤asymMoment L Γ p lam B := asymMoment_lower hL hΓ hp hlam.le B
  have hApos : 0<asymMoment L Γ p lam B := lt_of_lt_of_le zero_lt_one hA
  have huzz : 0<z := lt_of_lt_of_le zero_lt_one hz
  have hze : z+e≤z*(1+e) := by
    have hE : 0≤e := by dsimp [e]; positivity
    nlinarith
  have hh := Real.log_le_log hApos ((asym_cost_moment_bound hL hΓ hp hlam ha hd hsmall B).trans hze)
  change Real.log (asymMoment L Γ p lam B) ≤ Real.log z + e
  rw [Real.log_mul huzz.ne' (by dsimp [e]; positivity : (1+e) ≠ 0)] at hh
  have hee : Real.log (1+e) ≤ e := by
    have hi := Real.log_le_sub_one_of_pos (x:=1+e) (by dsimp [e]; positivity)
    linarith
  linarith

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.asym_cost_log_bound
