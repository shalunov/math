module
public import WeightedMixedLevi15
public import WeightedKernelMass15
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Measure
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan

def laplace (ε t:ℝ):ℝ:=Real.exp (-|t|/ε)/(2*ε)
def window (R:ℝ):ℝ→ℝ:=(Icc (-R) R).indicator (fun _=>1)

theorem laplace_mass {ε:ℝ} (ep:0<ε):Integrable (laplace ε) volume ∧ (∫t,laplace ε t)=1:=by
  let p:=fun t:ℝ=>Real.exp ((-ε⁻¹)*t)/(2*ε)
  let m:=fun t:ℝ=>Real.exp (ε⁻¹*t)/(2*ε)
  have hp:IntegrableOn p (Ioi 0):=(integrableOn_exp_mul_Ioi (neg_neg_of_pos (inv_pos.mpr ep)) 0).div_const _
  have hm:IntegrableOn m (Iic 0):=(integrableOn_exp_mul_Iic (inv_pos.mpr ep) 0).div_const _
  have eqp:EqOn (laplace ε) p (Ioi 0):=by intro t ht;dsimp [laplace,p];rw [abs_of_pos ht];congr 2;ring
  have eqm:EqOn (laplace ε) m (Iic 0):=by intro t ht;dsimp [laplace,m];rw [abs_of_nonpos ht];congr 2;ring
  have ip:IntegrableOn (laplace ε) (Ioi 0):=hp.congr_fun eqp.symm measurableSet_Ioi
  have im:IntegrableOn (laplace ε) (Iic 0):=hm.congr_fun eqm.symm measurableSet_Iic
  have ii:Integrable (laplace ε) volume:=by simpa using integrableOn_union.mpr ⟨im,ip⟩
  refine ⟨ii,?_⟩
  rw [←integral_add_compl measurableSet_Iic ii,compl_Iic,setIntegral_congr_fun measurableSet_Iic eqm,setIntegral_congr_fun measurableSet_Ioi eqp]
  dsimp [m,p]
  rw [integral_div,integral_div,integral_exp_mul_Iic (inv_pos.mpr ep),integral_exp_mul_Ioi (neg_neg_of_pos (inv_pos.mpr ep))]
  simp only [mul_zero,Real.exp_zero];field_simp;ring

theorem window_mass {R:ℝ} (rp:0≤R):Integrable (window R) volume ∧ (∫t,window R t)=2*R:=by
  refine ⟨integrable_indicator_iff measurableSet_Icc |>.mpr (integrableOn_const (by simp : volume (Icc (-R) R)≠⊤)),?_⟩
  rw [window,integral_indicator measurableSet_Icc,integral_const,measureReal_restrict_apply_univ,Real.volume_real_Icc_of_le (by linarith)]
  simp;ring

def slot (R:ℝ) (f:ℝ→ℝ) (z:ℂ):ℝ:=window R z.re*f z.im

theorem slot_mass {R:ℝ} (rp:0≤R) {f:ℝ→ℝ} (h:Integrable f volume):
    Integrable (slot R f) volume ∧ (∫z,slot R f z)=2*R*(∫t,f t):=by
  let g:=fun z:ℝ×ℝ=>window R z.1*f z.2
  have hh:=((window_mass rp).1.mul_prod h)
  have mp:=Complex.volume_preserving_equiv_real_prod
  refine ⟨(mp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mpr hh,?_⟩
  change (∫z,g (Complex.measurableEquivRealProd z))=_
  rw [mp.integral_comp',show (∫z:ℝ×ℝ,g z)=_ from integral_prod_mul (window R) f,(window_mass rp).2]

def kernelSlot (R ε:ℝ) (fast:Bool):ℂ→ℝ:=slot R (if fast then laplace ε else window R)
def kernel (R:ℝ) {e:ℕ} (K:Finset (Fin e)) (ε:Fin e→ℝ) (x:Vec e):ℝ:=∏i,kernelSlot R (ε i) (i∈K) (x i)
theorem kernel_mass {e:ℕ} (R:ℝ) (rp:0≤R) (K:Finset (Fin e)) (ε:Fin e→ℝ) (ep:∀i,0<ε i):
    Integrable (kernel R K ε) volume ∧ (∫x,kernel R K ε x)=∏i:Fin e,(2*R)*(if i∈K then 1 else 2*R):=by
  have all (i:Fin e):Integrable (kernelSlot R (ε i) (i∈K)) volume ∧
      (∫z,kernelSlot R (ε i) (i∈K) z)=2*R*(if i∈K then 1 else 2*R):=by
    by_cases hi:i∈K
    · simpa [kernelSlot,hi,(laplace_mass (ep i)).2] using slot_mass rp (laplace_mass (ep i)).1
    · simpa [kernelSlot,hi,(window_mass rp).2] using slot_mass rp (window_mass rp).1
  refine ⟨Integrable.fintype_prod (fun i=>(all i).1),?_⟩
  change (∫x:Vec e,∏i,kernelSlot R (ε i) (i∈K) (x i))=_
  rw [integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun i _=>(all i).2
end EAC.ResultI.Weighted15.Fan
end
