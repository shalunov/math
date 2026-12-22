module
public import WeightedRebasedDensity15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
/-- The tube estimate is preserved under an injective holomorphic change
of the specified 2-dimensional base (including its true real Jacobian). -/
theorem image_tube_integral (u:Vec 2) (r ε c:ℝ) (rp:0<r) (ep:0<ε)
    (φ:Vec 2→Vec 2) (df:∀w∈stripBox Finset.univ r r ε,DifferentiableAt ℝ φ (u+w))
    (inj:InjOn (fun w=>φ (u+w)) (stripBox Finset.univ r r ε))
    (f:Vec 2→ℝ) (integ:Integrable f volume) (nonn:∀x,0≤f x)
    (bd:∀w∈stripBox Finset.univ r r ε,c/ε^2 ≤ |(fderiv ℝ φ (u+w)).det| * f (φ (u+w))):
    (stripBoxConst (e:=2) Finset.univ r r).toReal*c≤∫x,f x:=by
  let K:=stripBox (e:=2) Finset.univ r r ε
  let W:=fun w=>φ (u+w)
  have der (w) (hw:w∈K):HasFDerivWithinAt W (fderiv ℝ φ (u+w)) K w:=by
    have t:HasFDerivAt (fun w:Vec 2=>u+w) (ContinuousLinearMap.id ℝ (Vec 2)) w:=(hasFDerivAt_id w).const_add _
    exact (by simpa [W] using ((df w hw).hasFDerivAt.comp w t) : HasFDerivAt W _ w).hasFDerivWithinAt
  have km:MeasurableSet K:=stripBox_meas .. 
  have vol:volume K=stripBoxConst (e:=2) Finset.univ r r*ENNReal.ofReal ε^2:=by
    simpa only [K,Finset.card_univ,Fintype.card_fin] using stripBox_volume (e:=2) Finset.univ r rp.le ε
  have fin:volume K≠⊤:=by rw [vol];exact ENNReal.mul_ne_top (stripBoxConst_ne_top (e:=2) Finset.univ r r) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have eq:=integral_image_eq_integral_abs_det_fderiv_smul volume km der inj f
  have ig:IntegrableOn (fun w=>|(fderiv ℝ φ (u+w)).det| * f (W w)) K volume:=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume km der inj f).mp integ.integrableOn
  have mono:=setIntegral_mono_on (μ:=volume) (integrableOn_const (C:=c/ε^2) fin) ig km bd
  change (∫x in W '' K,f x)=∫w in K,|(fderiv ℝ φ (u+w)).det| * f (W w) at eq
  rw [←eq,setIntegral_const,smul_eq_mul,Measure.real,vol,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal ep.le] at mono
  have le:=mono.trans (setIntegral_le_integral integ (ae_of_all _ nonn))
  have cancel:(stripBoxConst (e:=2) Finset.univ r r).toReal*ε^2*(c/ε^2)=(stripBoxConst (e:=2) Finset.univ r r).toReal*c:=by field_simp
  rwa [cancel] at le
end EAC.ResultI.Weighted15.Fan
end
