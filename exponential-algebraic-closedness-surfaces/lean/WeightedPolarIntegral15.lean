module
public import WeightedPolarCode15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15
variable {X:Type*} [MeasurableSpace X]

theorem polarCode_scale (t a b p q:ℝ):polarCode (t*a) (t*b) (t*p) (t*q)=(t:ℂ)*polarCode a b p q:=by
  apply Complex.ext <;>simp [polarCode,Complex.mul_re,Complex.mul_im] <;>ring
theorem quadReal_scale (t a b:ℝ) (z:ℂ) (u v:ℝ):quadReal (t*a) (t*b) ((t:ℂ)*z) u v=t*quadReal a b z u v:=by
  simp [quadReal,Complex.mul_re,Complex.mul_im];ring

theorem polarCode_integral (μ:Measure X) (a b p q:X→ℝ) (ai:Integrable a μ) (bi:Integrable b μ) (pi:Integrable p μ) (qi:Integrable q μ):
    Integrable (fun x=>polarCode (a x) (b x) (p x) (q x)) μ ∧
      (∫x,polarCode (a x) (b x) (p x) (q x) ∂μ)=polarCode (∫x,a x ∂μ) (∫x,b x ∂μ) (∫x,p x ∂μ) (∫x,q x ∂μ):=by
  let P:=fun x=>(p x-a x-b x)/2;let Q:=fun x=>(q x-a x-b x)/2
  have p':Integrable P μ:=((pi.sub ai).sub bi).div_const _
  have q':Integrable Q μ:=((qi.sub ai).sub bi).div_const _
  have eq (x):polarCode (a x) (b x) (p x) (q x)=(P x:ℂ)+(Q x:ℂ)*Complex.I:=Complex.mk_eq_add_mul_I .. 
  simp only [eq]
  constructor
  · exact p'.ofReal.add (q'.ofReal.mul_const _)
  · rw [integral_add p'.ofReal (q'.ofReal.mul_const _),integral_mul_const,integral_complex_ofReal,integral_complex_ofReal]
    dsimp only [P,Q];rw [integral_div,integral_div,integral_sub (f:=fun x=>p x-a x) (pi.sub ai) bi,integral_sub pi ai,integral_sub (f:=fun x=>q x-a x) (qi.sub ai) bi,integral_sub qi ai]
    exact (Complex.mk_eq_add_mul_I ..).symm

theorem quadReal_integral (μ:Measure X) (a b:X→ℝ) (z:X→ℂ) (u v:ℝ) (ai:Integrable a μ) (bi:Integrable b μ) (zi:Integrable z μ):
    Integrable (fun x=>quadReal (a x) (b x) (z x) u v) μ ∧
    (∫x,quadReal (a x) (b x) (z x) u v ∂μ)=quadReal (∫x,a x ∂μ) (∫x,b x ∂μ) (∫x,z x ∂μ) u v:=by
  let t:=u^2+v^2;let A:=fun x=>a x+t*b x;let B:=fun x=>u*(z x).re+v*(z x).im
  have iA:Integrable A μ:=ai.add (bi.const_mul _)
  have iB:Integrable B μ:=(zi.re.const_mul _).add (zi.im.const_mul _)
  constructor
  · exact iA.add (iB.const_mul _)
  · change (∫x,A x+2*B x ∂μ)=_
    rw [integral_add iA (iB.const_mul _),integral_const_mul]
    dsimp only [A,B];rw [integral_add ai (bi.const_mul _),integral_const_mul,integral_add (f:=fun x=>u*(z x).re) (g:=fun x=>v*(z x).im) (zi.re.const_mul _) (zi.im.const_mul _),integral_const_mul,integral_const_mul,show (∫x,(z x).re ∂μ)=(∫x,z x ∂μ).re from integral_re zi,show (∫x,(z x).im ∂μ)=(∫x,z x ∂μ).im from integral_im zi];rfl
end EAC.ResultI.Weighted15
end
