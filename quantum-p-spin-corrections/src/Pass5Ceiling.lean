module

public import ShapeScore
public import Paper3.LocalizedUpper

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Paper3.UnfrozenUpper
open Paper3.Lap

/-- Exact conversion from a Pass5 normalized majority-shape density to
    the original unnormalized bare law. No sign-factorization or
    Laplace-principle step is reintroduced. -/
theorem pass5_density_pullback {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ)
    {h : Paper3.Loop → ℝ} (hd : Density (shapeProb L Γ) h) :
    ∃ f : LoopDensity L Γ,
      (∀ F : Paper3.Loop → ℝ, Measurable F →
        (∀ w,F (shape L w)=F w) →
        (∫ w,F w ∂changeLaw (shapeProb L Γ) h) = ∫ w,F w ∂f.law) ∧
      logEntropy (Paper3.bare L Γ) f.val =
        entropy (shapeProb L Γ) h - Real.log ((shapeLaw L Γ).real univ) := by
  let m := shapeLaw L Γ
  let M := m.real univ
  have hM : 0<M := by dsimp [M,m]; rw [shape_mass hL hΓ]; exact Real.cosh_pos _
  have hnorm : shapeProb L Γ = ENNReal.ofReal M⁻¹ • m := rfl
  have hup (F : Paper3.Loop → ℝ) :
      (∫ w,F w ∂shapeProb L Γ)=M⁻¹*(∫ w,F w ∂m) := by
    rw [hnorm,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr hM).le,smul_eq_mul]
  have hIroute {F : Paper3.Loop → ℝ} (hh : Integrable F (shapeProb L Γ)) : Integrable F m := by
    rw [hnorm,integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hM))
      ENNReal.ofReal_ne_top] at hh
    exact hh
  let g : Paper3.Loop → ℝ := fun w=>M⁻¹*(h w)
  have hg : Measurable g := measurable_const.mul hd.meas
  have hg0 (w : Paper3.Loop) : 0≤g w := mul_nonneg (inv_pos.mpr hM).le (hd.nn w)
  have hgI : Integrable g m := (hIroute hd.int).const_mul _
  have hg1 : (∫ w,g w ∂m)=1 := by
    change (∫ w,M⁻¹*h w ∂m)=1
    rw [integral_const_mul,← hup h]
    exact hd.mass
  have entId (w : Paper3.Loop) :
      g w*Real.log (g w) = M⁻¹*(h w*Real.log (h w)) - Real.log M * g w := by
    by_cases hw : h w=0
    · simp [g,hw]
    have hp : 0<h w := lt_of_le_of_ne (hd.nn w) (Ne.symm hw)
    unfold g
    rw [Real.log_mul (inv_pos.mpr hM).ne' hp.ne',Real.log_inv]
    ring
  have hgE : Integrable (fun w=>g w*Real.log (g w)) m := by
    simp_rw [entId]
    exact ((hIroute hd.fin).const_mul _).sub (hgI.const_mul _)
  have hshape := Paper3.Lap.shape_meas L
  obtain ⟨f,hvf,he⟩ := shape_density_pullback (L:=L) (Γ:=Γ) hshape
    g hg hg0 hgI hg1 hgE
  refine ⟨f,?_,?_⟩
  · intro F hF hInv
    rw [hd.change,f.expect,hvf,hup]
    have hA : (∫ w,g w*F w ∂m)=
        ∫ w,g (shape L w)*F (shape L w) ∂Paper3.bare L Γ :=
      integral_map hshape.aemeasurable (hg.mul hF).aestronglyMeasurable
    simp_rw [hInv] at hA
    change M⁻¹*(∫ w,h w*F w ∂m) = ∫ w,g (shape L w)*F w ∂Paper3.bare L Γ
    rw [← hA]
    unfold g
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  · rw [he]
    change (∫ w,g w*Real.log (g w) ∂m)=_
    simp_rw [entId]
    rw [integral_sub ((hIroute hd.fin).const_mul _) (hgI.const_mul _),
      integral_const_mul,integral_const_mul,hg1,mul_one,← hup]
    rfl

theorem pass5_moving (w : Paper3.Loop) : moving w=activeLoop w := by
  unfold moving activeLoop
  by_cases h : w.2.1=0
  · simp [h]
  · simp [h,Nat.pos_of_ne_zero h]

theorem pass5_moving_shape (L : ℝ) (w : Paper3.Loop) : moving (shape L w)=moving w := by
  unfold moving shape
  split <;> rfl

theorem pass5_shapeSup_bound {L Γ d : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (hd : 0<d) (hd' : d≤1/2) (p : ℕ) :
    sSup (Paper3.Lap.shapeValues L Γ p d) ≤ L^2/4+sSup (scoreValues L Γ p d) := by
  haveI := shape_probability hL.le hΓ
  have hm : 0 < (shapeProb L Γ).real {atom true} := by
    rw [static_prob hL hΓ]; positivity
  obtain ⟨_,h₀,hh₀,ha₀,_⟩ := activity_base hm p L hd
  have hn : (Paper3.Lap.shapeValues L Γ p d).Nonempty :=
    ⟨_,h₀,hh₀,ha₀,rfl⟩
  apply csSup_le hn
  rintro v ⟨h,hh,hr,rfl⟩
  obtain ⟨f,hex,hent⟩ := pass5_density_pullback hL.le hΓ hh
  have hα : actProb f.law<d := by
    have he := hex moving moving_B.meas (pass5_moving_shape L)
    simp_rw [pass5_moving] at he hr
    unfold actProb
    rwa [← he]
  have hEn : energyP p L (changeLaw (shapeProb L Γ) h) = L^2/4-fullLoss L p f.law := by
    unfold energyP corr
    have he (z : ℝ×ℝ) :=
      hex (fun w=>Paper3.Thermo.pair w z) (Paper3.Thermo.pair_meas.comp (f := fun w : Paper3.Loop => (w, z))
        (measurable_id.prodMk measurable_const)) (fun w=>pair_shape L w z)
    simp_rw [he]
    linarith [centered_pair_score hL p f.law (hα.le.trans hd')]
  have hv : f.score p ∈ scoreValues L Γ p d := ⟨f,hα,rfl⟩
  have hs := le_csSup (scoreValues_bddAbove hL hΓ hd' p) hv
  unfold LoopDensity.score at hs
  linarith

/-- The original repeated-tuple and actual distinct-index strict
    classical upper coefficients, in the source order n first,
    p second, and for BOTH parities. The guard β<2√log 2 is not
    needed by this upper (it is needed for the matching unfrozen lower).
    Uses the exact independently proved Pass5 classical ceiling. -/
theorem pass5_strict_classical_upper {L Γ : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (hc : Paper3.free L Γ < Paper3.rem L) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ p : ℕ in atTop,
      (p:ℝ)*(Paper3.upper L Γ p-L^2/4)≤Γ^2+eps ∧
      (p:ℝ)*(limsup (fun n => Paper3.Distinct.pressure n p L Γ) atTop-L^2/4)≤Γ^2+eps := by
  obtain ⟨d,hd,hc⟩ := classical_ceiling hL hΓ hc
  intro eps he
  filter_upwards [hc, scoreSup_coefficient hL hΓ d (fun p=>(hd.2.2 p).1) hd.2.1 eps he,
    hd.2.1.eventually_lt_const (show 0<(1:ℝ)/2 by norm_num)] with p hceil hsup hdp
  have hs := pass5_shapeSup_bound hL hΓ (hd.2.2 p).1 hdp.le p
  have h1 : Paper3.upper L Γ p-L^2/4≤sSup (scoreValues L Γ p (d p)) :=
    by linarith [hceil.1.trans hs]
  have h2 : limsup (fun n => Paper3.Distinct.pressure n p L Γ) atTop-L^2/4
      ≤sSup (scoreValues L Γ p (d p)) :=
    by linarith [hceil.2.trans hs]
  exact ⟨(mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg p)).trans hsup,
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg p)).trans hsup⟩

end Paper3.UnfrozenUpper
