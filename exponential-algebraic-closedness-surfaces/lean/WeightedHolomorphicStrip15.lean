module
public import WeightedGlobalStrip15
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Function ENNReal
namespace EAC.ResultI.Weighted15

theorem complex_jacobian_sq {e:ℕ} (f:Vec e→Vec e) {v:Vec e} (df:DifferentiableAt ℂ f v):
    |(fderiv ℝ f v).det|=‖(fderiv ℂ f v).det‖^2:=by
  rw [df.fderiv_restrictScalars ℝ]
  change |LinearMap.det ((fderiv ℂ f v).toLinearMap.restrictScalars ℝ)|=_
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq,abs_of_nonneg (sq_nonneg _)]

theorem holomorphic_projection_smooth {e n:ℕ} {Ω:Set (Vec e)} {χ:Vec e→Vec n}
    (sm:ContDiffOn ℂ 1 χ Ω) (p:MvPolynomial (Fin n) ℂ):
    ContDiffOn ℂ 1 (fun v=>eval (χ v) p) Ω:=by
  apply p.induction_on (fun k=>?_) (fun a b ha hb=>?_) fun a i ha=>?_
  · simp [contDiffOn_const]
  · simp only [map_add];exact ha.add hb
  · simp only [map_mul,eval_X]
    exact ha.mul ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n=>ℂ) i).contDiff.contDiffOn.comp sm (fun _ _=>Set.mem_univ _))

def detDensity {e:ℕ} (f:Vec e→Vec e) (v:Vec e):ℝ≥0∞:=ENNReal.ofReal ‖(fderiv ℂ f v).det‖

theorem holomorphic_strip_atlas {n e:ℕ} (S:Set (Vec n)) (pr:ClosedPrime S) (dim:¬AtLeast S id (e+1))
    (p:Fin e→MvPolynomial (Fin n) ℂ):
    ∃D:ℕ,∀{I:Type} [Countable I] (Ω s:I→Set (Vec e)) (χ:I→Vec e→Vec n),
      (∀i,IsOpen (Ω i))→(∀i,MeasurableSet (s i))→(∀i,s i⊆Ω i)→
      (∀i,ContDiffOn ℂ 1 (χ i) (Ω i))→(∀i,InjOn (χ i) (s i))→(∀i,MapsTo (χ i) (s i) S)→
      Pairwise (Disjoint on (fun i=>χ i '' s i))→
      ∀(K:Finset (Fin e)) (R C ε:ℝ),0≤C→
      let F:=fun i v j=>eval (χ i v) (p j)
      (∀i,MapsTo (F i) (s i) (stripBox K R C ε))→
      (∑'i,∫⁻v in s i,detDensity (F i) v^2)≤D*stripBoxConst K R C*(ENNReal.ofReal ε)^K.card:=by
  obtain ⟨D,hd⟩:=algebraic_strip_atlas S pr dim p
  refine ⟨D,?_⟩
  intro I inst Ω s χ os ms sub sm inj hit sep K R C ε cp F fb
  have bound:=hd Ω s χ os ms sub (fun i=>(sm i).restrict_scalars ℝ) inj hit sep K R C ε cp fb
  have sf (i:I):ContDiffOn ℂ 1 (F i) (Ω i):=contDiffOn_pi.mpr fun j=>holomorphic_projection_smooth (sm i) (p j)
  have e' (i): (∫⁻v in s i,detDensity (F i) v^2)=∫⁻v in s i,ENNReal.ofReal |(fderiv ℝ (F i) v).det|:=by
    apply setLIntegral_congr_fun (ms i)
    intro x hx;change (ENNReal.ofReal ‖(fderiv ℂ (F i) x).det‖)^2=ENNReal.ofReal |(fderiv ℝ (F i) x).det|
    rw [complex_jacobian_sq _ (((sf i).contDiffAt ((os i).mem_nhds (sub i hx))).differentiableAt one_ne_zero),ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [e'];exact bound
end EAC.ResultI.Weighted15
end
