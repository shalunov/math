module
public import StrictDensityInterior16
public import StrictDensitySupport16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical ContDiff
namespace EAC.ResultI.StrictCone.Newton16.Density
variable {n:ℕ}
def bump1 (x:ℝ):ℝ:=Real.smoothTransition (1-x^2)
theorem bump1_smooth : ContDiff ℝ ∞ bump1:=Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
theorem bump1_range (x:ℝ):0≤bump1 x ∧ bump1 x≤1:=⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem bump1_zero : bump1 0=1:=by simp [bump1,Real.smoothTransition.one]
theorem bump1_off (x:ℝ)(nz:bump1 x≠0):‖x‖≤1:=by
  have a:0<1-x^2:=lt_of_not_ge (fun h=>nz (Real.smoothTransition.zero_of_nonpos h))
  rw [Real.norm_eq_abs,abs_le];constructor <;> nlinarith
structure Kernel (E:Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] where
  f:E→ℝ
  smooth:ContDiff ℝ ∞ f
  compact:HasCompactSupport f
  integrable:Integrable f
  unit:∫u,f u=1
  positive:0<f 0
  upper:ℝ
  upper_pos:0<upper
  bounds:∀x,0≤f x ∧ f x≤upper
  support:∀x,f x≠0→‖x‖≤1

noncomputable def normalized {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
    [ProperSpace E] [IsFiniteMeasureOnCompacts (volume:Measure E)] [Measure.IsOpenPosMeasure (volume:Measure E)]
    (f:E→ℝ)(sm:ContDiff ℝ ∞ f)(one:f 0=1)(bd:∀x,0≤f x ∧ f x≤1)(off:∀x,f x≠0→‖x‖≤1):Kernel E:=by
  have sup:tsupport f⊆closedBall 0 1:=closure_minimal (fun x hx=>mem_closedBall_zero_iff.mpr (off x hx)) isClosed_closedBall
  have comp:HasCompactSupport f:=isCompact_closedBall _ _ |>.of_isClosed_subset (isClosed_tsupport _) sup
  have fi:Integrable f:=sm.continuous.integrable_of_hasCompactSupport comp
  let a:=∫u,f u
  have ap:0<a:=integral_pos_of_integrable_nonneg_nonzero sm.continuous fi (fun x=>(bd _).1) (one ▸ one_ne_zero)
  refine ⟨fun u=>f u/a,sm.div_const _,?_,fi.div_const _,?_,?_,a⁻¹,inv_pos.mpr ap,?_,?_⟩
  · simp only [div_eq_mul_inv];exact comp.mul_right (f':=fun _=>a⁻¹)
  · simp only [div_eq_mul_inv,integral_mul_const];exact mul_inv_cancel₀ ap.ne'
  · rw [one];positivity
  · intro x;exact ⟨div_nonneg (bd x).1 ap.le,by simpa only [one_div] using div_le_div_of_nonneg_right (bd x).2 ap.le⟩
  · intro x nz;exact off x (fun hx=>nz (by rw [hx,zero_div]))

noncomputable def standard (n:ℕ):Kernel (Rate n):=by
  let f:=fun x:Rate n=>∏j,bump1 (x j)
  apply normalized f
  · exact contDiff_prod (fun i _=>bump1_smooth.comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin n=>ℝ) i).contDiff)
  · simp [f,bump1_zero]
  · intro x;exact ⟨Finset.prod_nonneg (fun _ _=>(bump1_range _).1),Finset.prod_le_one₀ (fun _ _=>(bump1_range _).1) (fun _ _=>(bump1_range _).2)⟩
  · intro x nz;apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro i
    exact bump1_off _ (fun z=>nz (Finset.prod_eq_zero (Finset.mem_univ i) z))

noncomputable def normal:Kernel (ℝ×ℝ):=by
  let f:=fun x:ℝ×ℝ=>bump1 x.1*bump1 x.2
  apply normalized f
  · exact (bump1_smooth.comp contDiff_fst).mul (bump1_smooth.comp contDiff_snd)
  · simp [f,bump1_zero]
  · intro x;exact ⟨mul_nonneg (bump1_range _).1 (bump1_range _).1, mul_le_one₀ (bump1_range _).2 (bump1_range _).1 (bump1_range _).2⟩
  · intro x nz;exact max_le (bump1_off x.1 (left_ne_zero_of_mul nz)) (bump1_off x.2 (right_ne_zero_of_mul nz))
end EAC.ResultI.StrictCone.Newton16.Density
end
