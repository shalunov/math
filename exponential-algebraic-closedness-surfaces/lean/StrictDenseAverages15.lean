module
public import StrictDyadicAverage15
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.ContinuousMap.Compact
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace EAC.ResultI.Phase15
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem dense_tests (A:Set E) (dense:(Submodule.span ℂ A).topologicalClosure=⊤)
    (S:ℝ→E→ₗ[ℂ]ℂ) (L:E→ₗ[ℂ]ℂ) (sbound:∀ᶠ t in atTop,∀x,‖S t x‖≤‖x‖) (lbound:∀x,‖L x‖≤‖x‖)
    (test:∀x∈A,Tendsto (fun t=>S t x) atTop (𝓝 (L x))) :
    ∀x,Tendsto (fun t=>S t x) atTop (𝓝 (L x)) := by
  have span:∀g∈Submodule.span ℂ A,Tendsto (fun t=>S t g) atTop (𝓝 (L g)):=by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx=>exact test x hx
    | zero=>simp
    | add x y _ _ xx yy=>simpa only [map_add] using xx.add yy
    | smul a x _ xx=>simpa only [map_smul,smul_eq_mul] using xx.const_mul a
  intro x;apply Metric.tendsto_nhds.mpr;intro e ep
  have cx:x∈closure (Submodule.span ℂ A:Set E):=by
    rw [←Submodule.topologicalClosure_coe,dense];trivial
  obtain ⟨g,hg,near⟩:=Metric.mem_closure_iff.mp cx (e/3) (by positivity)
  filter_upwards [sbound,Metric.tendsto_nhds.mp (span g hg) (e/3) (by positivity)] with t bound small
  have d1:dist (S t x) (S t g)≤dist x g:=by simpa only [dist_eq_norm,←map_sub] using bound (x-g)
  have d2:dist (L g) (L x)≤dist x g:=by rw [dist_comm (L g)];simpa only [dist_eq_norm,←map_sub] using lbound (x-g)
  linarith [dist_triangle (S t x) (S t g) (L x),dist_triangle (S t g) (L g) (L x)]

variable {X:Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] {μ:Measure X} [IsProbabilityMeasure μ]

def haarFunctional (μ:Measure X) [IsProbabilityMeasure μ]:C(X,ℂ)→ₗ[ℂ]ℂ where
  toFun f:=∫x,f x ∂μ
  map_add' f g:=integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c f:=integral_smul c f
theorem haar_bound (f:C(X,ℂ)) :‖haarFunctional μ f‖≤‖f‖:=by
  change ‖∫x,f x ∂μ‖≤‖f‖
  simpa only [probReal_univ,mul_one] using (norm_integral_le_of_norm_le_const (μ:=μ) (f:=(f: X→ℂ)) (.of_forall f.norm_coe_le_norm))

def sample (p:ℝ→X) (U:ℝ) (cont:ContinuousOn p (Ioi U)) (T:ℝ) : C(X,ℂ)→ₗ[ℂ]ℂ :=
  if ht:0<T ∧U<T then
    let inside : uIcc T (2*T)⊆Ioi U:=by rw [uIcc_of_le (by linarith [ht.1])]; exact fun x hx=>ht.2.trans_le hx.1
    let intg (f:C(X,ℂ)) :IntervalIntegrable (fun x=>f (p x)) volume T (2*T):=((f.continuous.comp_continuousOn cont).mono inside).intervalIntegrable
    { toFun:=fun f=>dyadicMean (fun x=>f (p x)) T
      map_add':=by intro f g;unfold dyadicMean;simp only [ContinuousMap.add_apply,intervalIntegral.integral_add (intg f) (intg g),mul_add]
      map_smul':=by intro a f;unfold dyadicMean;simp only [ContinuousMap.smul_apply,smul_eq_mul,intervalIntegral.integral_const_mul,RingHom.id_apply];ring }
  else 0

theorem sample_good (p:ℝ→X) (U:ℝ) (cont:ContinuousOn p (Ioi U)) :
    ∀ᶠ T:ℝ in atTop, (∀f:C(X,ℂ),sample p U cont T f=dyadicMean (fun x=>f (p x)) T) ∧ (∀f,‖sample p U cont T f‖≤‖f‖):=by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop U] with T tp ut
  have e (f:C(X,ℂ)) :sample p U cont T f=dyadicMean (fun x=>f (p x)) T:=by simp [sample,tp,ut]
  refine ⟨e,fun f=>?_⟩
  rw [e,dyadicMean,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp]
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=T) (b:=2*T) (f:=fun x=>f (p x)) (fun x _=>f.norm_coe_le_norm (p x))
  rw [show 2*T-T=T by ring,abs_of_pos tp] at h
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr tp.le)).trans_eq ?_
  field_simp
end EAC.ResultI.Phase15
end
