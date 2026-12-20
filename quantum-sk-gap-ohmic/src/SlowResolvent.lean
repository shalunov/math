module
public import SlowField


/-! Diff -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {σ τ μ : Measure ℝ} {r s t ε : ℝ} {z : ℂ}
open scoped ComplexConjugate
variable {u c : ℂ}

def slopeB6 (z x : ℂ) := (‖z‖/z.re)*‖x+z‖/(x.re*‖x‖)

theorem slopeB6le (h : 0 < z.re) :
    ∀ᶠ x in 𝓝[≠] z, 0 < x.re ∧ slopeB6 z x ≤ slopeB6 z z + 1 := by
  have j : ContinuousAt (slopeB6 z) z := by
    unfold slopeB6;fun_prop (disch := exact (mul_pos h (rn6 h)).ne')
  exact ((Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h)).and
    (j.eventually (ge_mem_nhds (lt_add_one _)))).filter_mono nhdsWithin_le_nhds

theorem rk6slope (h : 0 < z.re) (w : ℝ) (x : ℂ) (v : 0 < x.re) (a : x ≠ z) :
    ‖_root_.slope (fun y => rk6 (y^2) w) z x‖ ≤ slopeB6 z x := by
  rw [slope_def_field,show (rk6 (x^2) w-rk6 (z^2) w)/(x-z) =
    -rk6 (z^2) w*(x+z)/((w:ℂ)^2+x^2) by
      have := rne6 h w;have := rne6 v w;have := sub_ne_zero.mpr a
      unfold rk6;field_simp;ring,norm_div,norm_mul,norm_neg]
  exact div_le_div₀ (mul_nonneg (div_nonneg (norm_nonneg _) h.le) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (rb6 h _) (norm_nonneg _))
    (mul_pos v (rn6 v)) (rden6 v w)

theorem slopeInt6 {X : Type*} [MeasurableSpace X] {ρ : Measure X} {F : ℂ → X → ℂ}
    (i : Integrable (F z) ρ) (j : Integrable (F u) ρ) :
    Integrable (fun a => _root_.slope (fun x => F x a) z u) ρ ∧
    _root_.slope (fun x => ∫ a, F x a ∂ρ) z u = ∫ a, _root_.slope (fun x => F x a) z u ∂ρ := by
  simp only [slope_def_field,integral_div,integral_sub j i]
  exact ⟨(j.sub i).div_const _,trivial⟩

theorem diffInt6 {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {F : ℂ → X → ℂ} (i : Integrable (F z) ρ) (a : ∀ᶠ x in 𝓝[≠] z, Integrable (F x) ρ)
    (d : ∀ t, DifferentiableAt ℂ (fun x => F x t) z) {B : ℝ}
    (e : ∀ᶠ x in 𝓝[≠] z, ∀ t, ‖_root_.slope (fun y => F y t) z x‖ ≤ B) :
    DifferentiableAt ℂ (fun x => ∫ t, F x t ∂ρ) z := by
  let f x t := _root_.slope (fun y => F y t) z x
  have l := tendsto_integral_filter_of_dominated_convergence (μ:=ρ) (F:=f) (l:=𝓝[≠] z)
    (f:=fun t => deriv (fun y => F y t) z) (fun _ => B)
    (a.mono fun x j => (slopeInt6 i j).1.aestronglyMeasurable)
    (e.mono fun x h => ae_of_all _ h) (integrable_const _)
    (ae_of_all _ fun t => hasDerivAt_iff_tendsto_slope.mp (d t).hasDerivAt)
  exact (hasDerivAt_iff_tendsto_slope.mpr (l.congr' (a.mono fun x j => (slopeInt6 i j).2.symm))).differentiableAt

theorem csDiff6 [IsFiniteMeasure σ] (h : 0 < z.re) :
    DifferentiableAt ℂ (fun y => cs σ (y^2)) z := by
  apply diffInt6 (F:=fun x => rk6 (x^2)) (ri6 h)
    ((slopeB6le h).mono fun _ v => ri6 v.1) _ (B:=slopeB6 z z + 1)
  · filter_upwards [slopeB6le h,self_mem_nhdsWithin] with x v r
    exact fun w => (rk6slope h w x v.1 r).trans v.2
  · intro w;unfold rk6;fun_prop (disch:=exact rne6 h w)

end Marked
end
end

/-! Real -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {σ τ μ : Measure ℝ} {r s t ε : ℝ} {z : ℂ}

theorem st6s [IsFiniteMeasure σ] (h : ∀ᵐ w ∂σ, 0 < w) : Continuous (stieltjes σ) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun v => ?_) (integrable_const _) ?_
  · filter_upwards [h] with w a
    rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg v]
  filter_upwards [h] with w a
  exact ContinuousAt.tendsto (by fun_prop (disch:= positivity))

theorem st6top [IsFiniteMeasure σ] (h : ∀ᵐ w ∂σ, 0 < w) :
    Tendsto (stieltjes σ) atTop (𝓝 0) := by
  rw [←integral_zero ℝ ℝ (μ:=σ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun v => ?_) (integrable_const _) ?_
  · filter_upwards [h] with w a
    rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg v]
  filter_upwards with w
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide)))

theorem st6eq [IsFiniteMeasure σ] [IsFiniteMeasure τ] (p : ∀ᵐ w ∂σ, 0 < w)
    (n : ∀ᵐ w ∂τ, 0 < w) (m : mass σ * mass τ < 1) :
    ∃ q : Measure ℝ, IsFiniteMeasure q ∧ (∀ᵐ w ∂q, 0 < w) ∧
      ∀ s, stieltjes q s = stieltjes σ s/(1-stieltjes σ s * stieltjes τ s) := by
  let f (s : ℝ) := stieltjes σ s/(1-stieltjes σ s * stieltjes τ s)
  let g (z : ℂ) := z*cs σ (z^2)/(1-cs σ (z^2)*cs τ (z^2))
  have e : 1-stieltjes σ 0 * stieltjes τ 0 ≠ 0 := by rw [static6 p,static6 n];exact sub_ne_zero.mpr m.ne'
  have h : ContinuousAt f 0 := (st6s p).continuousAt.div
    (continuousAt_const.sub ((st6s p).continuousAt.mul (st6s n).continuousAt)) e
  have v : Tendsto f atTop (𝓝 0) := by
    have t := (st6top p).div ((tendsto_const_nhds (x:=(1:ℝ))).sub ((st6top p).mul (st6top n))) (by norm_num)
    simp only [zero_mul,sub_zero,div_one] at t;exact t
  have a (z : ℂ) (b : 0 < z.re) : DifferentiableAt ℂ g z :=
    (differentiableAt_id.mul (csDiff6 b)).div
      ((differentiableAt_const _).sub ((csDiff6 b).mul (csDiff6 b))) (pass6 b m).1
  have j (s : ℝ) (b : 0 < s) : (g s).re/s = f s := by
    unfold g f
    rw [csAxis,csAxis,←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_one,
      ←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    field_simp
  obtain ⟨q,fi,u,y⟩ := positiveReal6 a (fun _ b => (pass6 b m).2) j
    h.continuousWithinAt.tendsto v
  refine ⟨_,fi,u,fun s => ?_⟩
  rcases lt_trichotomy s 0 with d|d|d
  · simpa [f,stieltjes] using y (-s) (neg_pos.mpr d)
  · subst s
    exact tendsto_nhds_unique (((st6s u).continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)).tendsto
      (h.continuousWithinAt.tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx;exact (y x hx).symm))
  exact y s d

end Marked
end
end


#check Marked.slopeB6le
#print axioms Marked.slopeB6le
#check Marked.rk6slope
#print axioms Marked.rk6slope
#check Marked.slopeInt6
#print axioms Marked.slopeInt6
#check Marked.diffInt6
#print axioms Marked.diffInt6
#check Marked.csDiff6
#print axioms Marked.csDiff6
#check Marked.st6s
#print axioms Marked.st6s
#check Marked.st6top
#print axioms Marked.st6top
#check Marked.st6eq
#print axioms Marked.st6eq
