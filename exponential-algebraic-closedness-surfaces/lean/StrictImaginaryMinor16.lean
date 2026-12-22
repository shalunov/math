module
public import StrictOrdinaryJointCenters16
public import StrictAnalyticImplicit14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Freeze15
variable {d n:ℕ}
def RealRead (d:ℕ):Vec d→L[ℝ]WeightCone d:=
  ContinuousLinearMap.pi (fun i=>Complex.reCLM.comp (ContinuousLinearMap.proj (R:=ℝ) i))
def ImagRead (d:ℕ):Vec d→L[ℝ]WeightCone d:=
  ContinuousLinearMap.pi (fun i=>Complex.imCLM.comp (ContinuousLinearMap.proj (R:=ℝ) i))
def RealLift (d:ℕ):WeightCone d→L[ℝ]Vec d:=
  ContinuousLinearMap.pi (fun i=>Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R:=ℝ) i))
def ImagLift (d:ℕ):WeightCone d→L[ℝ]Vec d:=Complex.I • RealLift d
theorem imagLift_val (x:WeightCone d):ImagLift d x=imagCenter x:=rfl
theorem CLM_imag (D:Vec d→L[ℂ]Vec n) (u:WeightCone d):
    D (imagCenter u)=Complex.I • D (liftWeight u):=by
  rw [←map_smul];rfl

theorem re_center_deriv {g:Vec d→Vec n}{x:WeightCone d}(an:AnalyticAt ℂ g (imagCenter x))
    (pure:∀ᶠy in 𝓝 x,realVector (g (imagCenter y))=0):
    ∀u:WeightCone d,∀i,(fderiv ℂ g (imagCenter x) (liftWeight u) i).im=0:=by
  let D:=fderiv ℂ g (imagCenter x)
  let h:=fun u:WeightCone d=>RealRead n (g (ImagLift d u))
  have hd:HasFDerivAt h ((RealRead n).comp ((D.restrictScalars ℝ).comp (ImagLift d))) x:=
    (RealRead n).hasFDerivAt.comp x ((an.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x (ImagLift d).hasFDerivAt)
  have z:h=ᶠ[𝓝 x] fun _=>0:=pure
  have same:=hd.unique ((hasFDerivAt_const (0:WeightCone n) x).congr_of_eventuallyEq z)
  intro u i;have eq:=congrFun (DFunLike.congr_fun same u) i
  change (D (imagCenter u) i).re=0 at eq
  rw [CLM_imag] at eq;simpa [Pi.smul_apply,smul_eq_mul,Complex.mul_re] using eq

theorem complex_inj {D:Vec d→L[ℂ]Vec n}
    (pure:∀u:WeightCone d,∀i,(D (liftWeight u) i).im=0)
    (inj:Function.Injective (realInput D)):Function.Injective D:=by
  apply (injective_iff_map_eq_zero D.toLinearMap).mpr
  intro z dead
  let a:=realVector z
  let b:=ImagRead d z
  have eq:z=liftWeight a+Complex.I•liftWeight b:=by
    funext i;apply Complex.ext <;> simp [a,b,realVector,ImagRead,liftWeight,Complex.mul_re,Complex.mul_im,smul_eq_mul]
  have d0:D (liftWeight a)+Complex.I•D (liftWeight b)=0:=by rw [←D.map_smul,←D.map_add,←eq];exact dead
  have za:realInput D a=0:=by
    funext i;have re:=congrArg Complex.re (congrFun d0 i)
    simpa [realInput,realVector,Pi.smul_apply,smul_eq_mul,Complex.mul_re,pure] using re
  have zb:realInput D b=0:=by
    funext i;have im:=congrArg Complex.im (congrFun d0 i)
    simpa [realInput,realVector,Pi.smul_apply,smul_eq_mul,Complex.mul_im,pure] using im
  have a0:a=0:=inj (za.trans (map_zero _).symm)
  have b0:b=0:=inj (zb.trans (map_zero _).symm)
  rw [eq,a0,b0];funext i;simp [liftWeight]
end EAC.ResultI.StrictCone.OrdLift16
end
