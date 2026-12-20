module
public import SKLeftRingHoeffding
public import SKActualAmpOptimizerClusters

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Finset
open scoped NNReal ENNReal Classical
namespace SK

/-- A sharp quadratic coefficient with explicit cubic exponential
remainder, valid on the whole real line. -/
theorem r102_exp_quadratic_remainder (z : ℝ) :
    Real.exp z ≤ 1+z+z^2/2+|z|^3*Real.exp |z| := by
  have q := Complex.norm_exp_sub_sum_le_norm_mul_exp (z : ℂ) 3
  have p : (∑ n ∈ Finset.range 3, (z : ℂ)^n/n.factorial) = (1:ℂ)+(z:ℂ)+(z:ℂ)^2/2 := by
    norm_num [Finset.sum_range_succ]
  rw [p] at q
  have e : ((Real.exp z-1-z-z^2/2 : ℝ) : ℂ) =
      Complex.exp (z:ℂ) - ((1:ℂ)+(z:ℂ)+(z:ℂ)^2/2) := by
    push_cast
    ring
  rw [← e,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at q
  linarith [(le_abs_self (Real.exp z-1-z-z^2/2)).trans q]

theorem r102_exp_quadratic_le_of_bound {z R : ℝ} (h : |z| ≤ R) :
    Real.exp z ≤ 1+z+(1/2+R*Real.exp R)*z^2 := by
  have a := mul_le_mul h (Real.exp_le_exp.mpr h) (Real.exp_pos _).le
    ((abs_nonneg _).trans h)
  have b := mul_le_mul_of_nonneg_right a (sq_nonneg z)
  have q := r102_exp_quadratic_remainder z
  rw [show |z|^3*Real.exp |z| = (|z| * Real.exp |z|)*z^2 by
    rw [pow_succ' |z| 2,sq_abs]; ring] at q
  linarith

variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]

/-- Sharp-to-second-order tilted log MGF for any bounded centered
observable, without a differentiability assumption on log MGF. -/
theorem r102_centered_log_mgf_bound {Z : P → ℝ} (hZ : Tame Z) {R : ℝ}
    (h0 : (∫ p, Z p ∂μ)=0) (hb : ∀ p, |Z p|≤R) :
    Real.log (∫ p, Real.exp (Z p) ∂μ) ≤ (1/2+R*Real.exp R)*(∫ p, (Z p)^2 ∂μ) := by
  let C := 1/2+R*Real.exp R
  have h1 : Integrable (fun p => (Z p)^2) μ := by
    simpa only [pow_two] using tame_int (μ:=μ) (tame_mul hZ hZ)
  have h2 : Integrable (fun p => 1+Z p) μ := (integrable_const 1).add (tame_int hZ)
  have h3 : Integrable (fun p => C*(Z p)^2) μ := h1.const_mul C
  have q := integral_mono (tame_int (μ:=μ) (tame_exp hZ)) (h2.add h3)
    (fun p => r102_exp_quadratic_le_of_bound (hb p))
  change (∫ p, Real.exp (Z p) ∂μ) ≤ ∫ p, (1+Z p)+C*(Z p)^2 ∂μ at q
  rw [integral_add h2 h3,integral_add (integrable_const _) (tame_int hZ),h0,add_zero,
    integral_const,probReal_univ,one_smul,integral_const_mul] at q
  have hp : 0 < ∫ p, Real.exp (Z p) ∂μ := expo_pos (μ:=μ) hZ
  exact (Real.log_le_sub_one_of_pos hp).trans (by
    change _ ≤ C * (∫ p, Z p ^ 2 ∂μ)
    linarith [q])

theorem r102_tilted_variance_upper {V f : P → ℝ} (hV : Tame V) (hf : Tame f) {R : ℝ}
    (bnd : ∀ p, |f p| ≤ R) :
    let m := expoE μ V f
    Real.log (expoZ μ (V+f)) ≤ Real.log (expoZ μ V) + m +
      (1/2+(2*R)*Real.exp (2*R))*(∫ p, (f p-m)^2 ∂μ.tilted V) := by
  let ν := μ.tilted V
  let m := expoE μ V f
  let Z : P → ℝ := fun p => f p-m
  have := isProbabilityMeasure_tilted (tame_int (μ:=μ) (tame_exp hV))
  have hR : 0 ≤ R := by
    obtain ⟨p⟩ := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (bnd p)
  have bm : |m|≤R := expo_bound hV hf bnd
  have bz (p : P) : |Z p|≤2*R := by
    have e := abs_sub_le (f p) 0 m
    simp only [sub_zero,zero_sub,abs_neg] at e
    dsimp [Z]
    linarith [e,bnd p,bm]
  have hZ : Tame Z := ⟨hf.1.sub measurable_const,2*R,bz⟩
  have c : (∫ p, Z p ∂ν)=0 := by
    unfold Z
    rw [integral_sub (tame_int (μ:=ν) hf) (integrable_const _),
      expo_mean_eq_tilted_integral V f,integral_const,probReal_univ,one_smul,sub_self]
  have q := r102_centered_log_mgf_bound (μ:=ν) hZ c bz
  have ef : (∫ p, Real.exp (Z p) ∂ν) = (expoZ μ (V+f)/expoZ μ V)*Real.exp (-m) := by
    unfold ν
    rw [integral_exp_tilted]
    have e (p : P) : Real.exp ((V+Z) p) = Real.exp ((V+f) p)*Real.exp (-m) := by
      rw [← Real.exp_add]
      congr 1
      simp only [Pi.add_apply,Z]
      ring
    simp_rw [e,integral_mul_const]
    unfold expoZ
    ring
  have v := expo_pos (μ:=μ) hV
  have w : 0 < expoZ μ (V+f) := expo_pos (μ:=μ) (tame_add hV hf)
  rw [ef,Real.log_mul (div_pos w v).ne' (Real.exp_pos _).ne',
    Real.log_div w.ne' v.ne',Real.log_exp] at q
  change _ ≤ _ + m + (1/2+(2*R)*Real.exp (2*R))*(∫ p, (Z p)^2 ∂ν)
  linarith only [q]

variable {Γ β : ℝ}

/-- Actual one-spin variance at a fixed true marked loop law. -/
def R102RingDyadVarianceBound (Γ β : ℝ) (X : Kern) (B : ℝ) : Prop :=
  ∀ H : Kern, let μ := freeLoops 1 Γ β
    let V := localMark β X
    let f := localMark β H
    let m := expoE μ V f
    (∫ p, (f p-m)^2 ∂μ.tilted V) ≤ B*‖H‖^2

theorem r102_ring_pressure_growth_of_variance (hg : 0 ≤ Γ) (hb : 0 < β) {X D : Kern}
    {B : ℝ} (_b0 : 0 ≤ B) (hV : R102RingDyadVarianceBound Γ β X B)
    (hD : ringFixed Γ β X D) (Y : Kern) :
    ringFree Γ β Y ≤ ringFree Γ β X + inner ℝ (Y-X) D +
      ((1/2+(2*‖Y-X‖)*Real.exp (2*‖Y-X‖))*B)*‖Y-X‖^2 := by
  have := free_prob hg hb 1
  let R := ‖Y-X‖
  let C := 1/2+(2*R)*Real.exp (2*R)
  have hC : 0 ≤ C := by unfold C R; positivity
  have q := r102_tilted_variance_upper (μ:=freeLoops 1 Γ β) (local_tilt_tame β X 1)
    (local_tilt_tame β (Y-X) 1) (R:=R) (fun p => by
      simpa only [localMark,Nat.cast_one,one_mul,R] using
        (abs_real_inner_le_norm (Y-X) (Qblock β p)).trans
          (mul_le_of_le_one_right (norm_nonneg _) (cross_unit β p p)))
  have add : localMark (n:=1) β X+localMark β (Y-X)=localMark β Y := by
    funext p
    simp [localMark,inner_sub_left]
  dsimp only at q
  rw [add,hD (Y-X)] at q
  refine q.trans ?_
  change _ ≤ _ + inner ℝ (Y-X) D + C*B*R^2
  rw [mul_assoc C]
  have qv := hV (Y-X)
  dsimp only at qv
  rw [hD (Y-X)] at qv
  have p := mul_le_mul_of_nonneg_left qv hC
  change ringFree Γ β X + inner ℝ (Y-X) D + C*(∫ p,
    (localMark β (Y-X) p-inner ℝ (Y-X) D)^2 ∂(freeLoops 1 Γ β).tilted (localMark β X)) ≤ _
  exact add_le_add_right p _

/-- A strict base variance cut gives an actual neighborhood where
the pressure ceiling has the required strict quadratic growth. -/
theorem r102_ring_local_growth_of_strict_variance (hg : 0 ≤ Γ) (hb : 0 < β)
    {X D : Kern} {B : ℝ} (b0 : 0 ≤ B) (strict : β^2*(B/2)<1)
    (v : R102RingDyadVarianceBound Γ β X B) (fixed : ringFixed Γ β X D) :
    ∃ ρ κ : ℝ, 0<ρ ∧ 0≤κ ∧ β^2*κ<1 ∧ ∀ Y : Kern, ‖Y-X‖<ρ →
      ringFree Γ β Y ≤ ringFree Γ β X + inner ℝ (Y-X) D + κ*‖Y-X‖^2 := by
  let f : ℝ → ℝ := fun r => (1/2+(2*r)*Real.exp (2*r))*B
  have h : B/2 < 1/β^2 := (lt_div_iff₀ (sq_pos_of_pos hb)).2 (by linarith)
  let κ := (B/2+1/β^2)/2
  have k0 : 0 ≤ κ := by unfold κ; positivity
  have klt : κ < 1/β^2 := by dsimp [κ]; linarith
  have k2 : β^2*κ<1 := by linarith [(lt_div_iff₀ (sq_pos_of_pos hb)).1 klt]
  have e0 : f 0=B/2 := by unfold f; norm_num; ring
  have fk : f 0<κ := by rw [e0]; dsimp [κ]; linarith
  have cf : Continuous f := by unfold f; fun_prop
  have S : {r | f r < κ} ∈ 𝓝 (0:ℝ) := cf.continuousAt.preimage_mem_nhds (Iio_mem_nhds fk)
  obtain ⟨ρ,rp,sub⟩ := Metric.mem_nhds_iff.mp S
  refine ⟨ρ,κ,rp,k0,k2,fun Y hy => ?_⟩
  have e : f ‖Y-X‖<κ := sub (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (norm_nonneg (Y-X))]
    using hy)
  refine (r102_ring_pressure_growth_of_variance hg hb b0 v fixed Y).trans ?_
  have p := mul_le_mul_of_nonneg_right e.le (sq_nonneg ‖Y-X‖)
  change ringFree Γ β X + inner ℝ (Y-X) D + f ‖Y-X‖*‖Y-X‖^2 ≤ _
  linarith only [p]

/-- Full β local pressure upper based on sharp strict base variance and
localization of ONE genuine nearby optimizer, not stationarity of its ring
or success of all optimizers. -/
theorem r102_actual_left_of_strict_variance_localization (hg : 0 ≤ Γ) (hb : 0 < β) {D : Kern}
    (d : D∈optimizerSet β (physicalF Γ β) 0)
    (touch : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    {B : ℝ} (b0 : 0 ≤ B) (strict : β^2*(B/2)<1)
    (v : R102RingDyadVarianceBound Γ β (ringField β 1 D) B)
    (nearby : ∀ ρ>0, ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ Y ∈ ampCenters Γ β t,
      ‖ringField β t Y-ringField β 1 D‖<ρ) :
    ActualLeftFieldQuadratic Γ β D := by
  have e : shiftedMark (β^2/4) 0 D = ringField β 1 D := by simp [shiftedMark,ringField,circleScale]
  have fixed := ring_at_contact hg hb (K:=0) d (by simpa only [e] using touch)
  rw [e] at fixed
  obtain ⟨ρ,κ,rp,k0,ks,growth⟩ := r102_ring_local_growth_of_strict_variance hg hb b0 strict v fixed
  apply actual_left_field_quadratic_of_wick_growth hg hb touch k0 ks
  exact (nearby ρ rp).mono fun t ⟨Y,y,h⟩ => ⟨Y,y,growth _ h⟩

end SK
end
end
