module
public import StrictCircleMean16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Cauchy
abbrev Grid (d:ℕ):=Fin d→Circle
abbrev Functions (d:ℕ):=C(Grid d,ℂ)
variable {d:ℕ}

def face (f:Functions (d+1)) (a:Circle):Functions d :=
  ⟨fun t=>f (Fin.cons a t),f.continuous.comp (continuous_const.finCons continuous_id)⟩
theorem face_cont (f:Functions (d+1)):Continuous (face f):=by
  let k : C(Circle × Grid d,ℂ):=⟨fun v=>f (Fin.cons v.1 v.2),f.continuous.comp (Continuous.finCons (A:=fun _:Fin (d+1)=>Circle) continuous_fst continuous_snd)⟩
  exact k.curry.continuous
def sliceMean (L:Functions d→L[ℂ]ℂ) (f:Functions (d+1)):C(Circle,ℂ):=
  ⟨fun a=>L (face f a),L.continuous.comp (face_cont f)⟩
def stepLinear (L:Functions d→L[ℂ]ℂ):Functions (d+1)→ₗ[ℂ]ℂ where
  toFun f:=mean (sliceMean L f)
  map_add' f g:=by
    rw [←map_add];congr 1;ext a;change L (face (f+g) a)=L (face f a)+L (face g a)
    rw [←map_add];rfl
  map_smul' a f:=by
    change mean (sliceMean L (a • f))=a • mean (sliceMean L f)
    rw [←map_smul];congr 1;ext i;change L (face (a • f) i)=a • L (face f i)
    rw [←map_smul];rfl
def step (L:Functions d→L[ℂ]ℂ):Functions (d+1)→L[ℂ]ℂ:=(stepLinear L).mkContinuous ‖L‖ fun f=>by
  apply (mean_bound (sliceMean L f)).trans
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro a;apply (L.le_opNorm _).trans
  exact mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun z=>f.norm_coe_le_norm _) (norm_nonneg _)

def iterMean : (d:ℕ)→Functions d→L[ℂ]ℂ
  | 0=>ContinuousMap.evalCLM ℂ Fin.elim0
  | n+1=>step (iterMean n)

def coordinate (i:Fin d):Functions d:=⟨fun t=>(t i).val,continuous_subtype_val.comp (continuous_apply i)⟩
def den (i:Fin d) (x:Vec d):Functions d:=coordinate i-ContinuousMap.const _ (x i)
theorem den_an (i:Fin d) (x:Vec d):AnalyticAt ℂ (den i) x:=by
  let L:=algebraMapCLM ℂ (Functions d)
  exact (show AnalyticAt ℂ (fun _:Vec d=>coordinate i) x from analyticAt_const).sub
    ((L.analyticAt _).comp (analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec d→Vec d) x from analyticAt_id) i))
theorem du {x:Vec d} (hx:∀i,‖x i‖<rad) (i:Fin d):IsUnit (den i x):=by
  apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
  intro v;change (v i).val-x i≠0
  apply sub_ne_zero.mpr;intro eq
  have n:=mem_sphere_zero_iff_norm.mp (v i).2
  rw [eq] at n;exact (hx i).ne n

def kernel (x:Vec d):Functions d:=∏i,coordinate i * Ring.inverse (den i x)
theorem kernel_an {x:Vec d} (hx:∀i,‖x i‖<rad):AnalyticAt ℂ kernel x:=by
  apply Finset.analyticAt_fun_prod;intro i _
  apply analyticAt_const.mul
  have a:AnalyticAt ℂ Ring.inverse (den i x):=analyticAt_inverse (𝕜:=ℂ) (du hx i).unit
  exact a.comp (den_an i x)
theorem kernel_spec {x:Vec d} (hx:∀i,‖x i‖<rad) (v:Grid d):
    kernel x v=∏i,(v i).val/((v i).val-x i) := by
  unfold kernel;rw [ContinuousMap.prod_apply];apply Finset.prod_congr rfl;intro i _
  have e:=congrArg (fun f:Functions d=>f v) (Ring.inverse_mul_cancel _ (du hx i))
  change Ring.inverse (den i x) v*((v i).val-x i)=1 at e
  have nz:(v i).val-x i≠0:=(ContinuousMap.isUnit_iff_forall_ne_zero _).mp (du hx i) v
  change (v i).val*_=_;rw [eq_div_iff nz,mul_assoc,e,mul_one]

end EAC.ResultI.Toric16.Cauchy
end
