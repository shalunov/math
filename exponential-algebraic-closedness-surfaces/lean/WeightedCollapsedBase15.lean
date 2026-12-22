module
public import WeightedThinMap15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace EAC.ResultI.Weighted15

theorem re_level_null (r:ℝ):(volume:Measure ℂ) {x|x.re=r}=0:=by
  let E:=Complex.measurableEquivRealProd
  have he:{x:ℂ|x.re=r}=E ⁻¹' (({r}:Set ℝ) ×ˢ univ):=by ext x;simp [E]
  rw [he,Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  change ((volume:Measure ℝ).prod volume) ({r} ×ˢ univ)=0
  simp

/-- Specialization ε=0 crushes the imaginary axes but leaves an atomless law
in *every* coordinate on the finite reference box. -/
theorem collapsed_generic {e:ℕ} (K:Finset (Fin e)) (R C:ℝ)
    (p:MvPolynomial (Fin e) ℂ) (np:p≠0):
    ∀ᵐ x ∂(volume.restrict (stripBox K R C 1)),MvPolynomial.eval (thin K 0 x) p≠0:=by
  classical
  let b:=fun i:Fin e=>stripRect R (if i∈K then C*1 else R)
  let μ:=fun i:Fin e=>(volume:Measure ℂ).restrict (b i)
  let τ:=fun i:Fin e=>thinCoord (if i∈K then 0 else 1)
  have hm (i:Fin e):Measurable (τ i):=(continuous_thinCoord.comp (continuous_const.prodMk continuous_id)).measurable
  haveI (i:Fin e):IsFiniteMeasure (μ i):=isFiniteMeasure_restrict.mpr (by
    dsimp [b];rw [stripRect_volume];exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  haveI (i:Fin e):NullSingletonClass ((μ i).map (τ i)):=by
    refine ⟨fun z=>?_⟩
    rw [Measure.map_apply (hm i) (measurableSet_singleton z)]
    apply measure_mono_null _ (show μ i {x | x.re = z.re}=0 from
      le_zero_iff.mp (((Measure.le_iff'.mp Measure.restrict_le_self) _).trans (re_level_null z.re).le))
    intro x hx;have eq:=congrArg Complex.re (show τ i x=z from hx);exact eq
  have ae:=generic_polynomial_ae e (fun i=>(μ i).map (τ i)) p np
  have mp:(Measure.pi μ).map (thin K 0)=Measure.pi (fun i=>(μ i).map (τ i)):=Measure.pi_map_pi (fun i=>(hm i).aemeasurable)
  have m:Measurable (thin K 0):=((continuous_thin K).comp (continuous_const.prodMk continuous_id)).measurable
  rw [←mp,ae_map_iff m.aemeasurable (isOpen_ne_fun p.continuous_eval continuous_const).measurableSet] at ae
  change ∀ᵐ x ∂((Measure.pi (fun _:Fin e=>(volume:Measure ℂ))).restrict (Set.pi univ b)),_
  rw [Measure.restrict_pi_pi];exact ae

theorem thin_preimage_box {e:ℕ} (K:Finset (Fin e)) (R C:ℝ) {ε:ℝ} (ep:0<ε):
    thin K ε ⁻¹' stripBox K R C ε=stripBox K R C 1:=by
  classical
  ext x
  simp only [Set.mem_preimage,stripBox,Set.mem_univ_pi]
  apply forall_congr';intro i
  by_cases hi:i∈K
  · simp only [hi,if_true,thin,stripRect,Set.mem_preimage,Complex.measurableEquivRealProd_apply,
      Set.mem_prod,Set.mem_Icc,thinCoord,mul_one]
    have l:- (C*ε)≤ε*(x i).im ↔ -C≤(x i).im:=by
      rw [show -(C*ε)=ε*(-C) by ring, mul_le_mul_iff_right₀ ep]
    have r:ε*(x i).im≤C*ε ↔ (x i).im≤C:=by rw [mul_comm C, mul_le_mul_iff_right₀ ep]
    simp only [l,r]
  · simp [thin,hi,thinCoord,stripRect]
end EAC.ResultI.Weighted15
end
