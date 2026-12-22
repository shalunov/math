module
public import WeightedWallTranslation16
public import WeightedShellEntries16
public import WeightedFiniteZero15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial CompactlySupportedContinuousMap
open scoped Classical CompactlySupported ContDiff ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open Shell16
variable {n m:ℕ} {I:Type} {J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def GlobalWeights {O:Type*} (w:Fin n→ℕ)(a:ℕ)(A:O→Vec n→L[ℂ]ℂ):Prop:=
  ∀x:Vec n,∀t:ℂ,∀i,A i (weightScale w t x)=t^a*A i x
theorem block_global (w:Fin n→ℕ)(a:ℕ)(e:Fin m→Fin n)(p:I→Fin m→ℚ)(we:∀j,w (e j)=a):
    GlobalWeights w a (blockRow e p):=by
  intro x t i
  simp only [blockRow, _root_.sum_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,weightScale,we,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring

def coordBase (s:Fin 2→Fin n):Fin 2→Normal14.BP n:=fun i=>X (s i)
theorem coord_base (s:Fin 2→Fin n) (x:Vec n)(i:Fin 2):eval x (coordBase s i)=x (s i):=eval_X _

theorem cyl_motion_mem (K:RadiusLaw n) {S:Set (Vec n)} (act:∀x∈S,∀t:ℂ,t≠0→weightScale K.w t x∈S)(c:ℝ)(x:Vec (n+1)):
    K.dilate c x∈cylinder S↔x∈cylinder S:=by
  change tailVec (K.dilate c x)∈S↔tailVec x∈S
  rw [tail_scale];let t:=Real.exp (c/K.a)
  have nz:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  refine ⟨fun hx=>?_,fun hx=>act _ hx _ nz⟩
  have back:=act _ hx _ (inv_ne_zero nz)
  have eq:weightScale K.w ((t:ℂ)⁻¹) (weightScale K.w (t:ℂ) (tailVec x))=tailVec x:=by
    funext i;simp [weightScale,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero (K.w i) nz)]
  exact eq ▸ back

theorem dil_displaced (K:RadiusLaw n)(A:I→Vec n→L[ℂ]ℂ)(a:I→ℝ)(aw:GlobalWeights K.w K.a A)(c:ℝ)(i:I)(x:Vec (n+1)):
    displace A a i (K.dilate c x)=(Real.exp c:ℂ)*displace A a i x:=by
  change A i (tailVec (K.dilate c x))+(a i:ℂ)*(K.dilate c x) 0=(_ :ℂ)*(A i (tailVec x)+(a i:ℂ)*x 0)
  rw [tail_scale,time_scale,aw,←Complex.ofReal_pow,←Real.exp_nat_mul]
  have eq: (K.a:ℝ)*(c/K.a)=c:=by field_simp [show (K.a:ℝ)≠0 by exact_mod_cast K.ap.ne']
  rw [eq];ring
theorem dil_stationary (K:RadiusLaw n)(B:J→Vec n→L[ℂ]ℂ)(b:ℕ)(bw:GlobalWeights K.w b B)(c:ℝ)(i:J)(x:Vec (n+1)):
    displace B 0 i (K.dilate c x)=(Real.exp (((b:ℝ)/K.a)*c):ℂ)*displace B 0 i x:=by
  change B i (tailVec (K.dilate c x))+((0:ℝ):ℂ)*(K.dilate c x) 0=(_ :ℂ)*(B i (tailVec x)+((0:ℝ):ℂ)*x 0)
  rw [tail_scale,bw,←Complex.ofReal_pow,←Real.exp_nat_mul]
  simp only [Complex.ofReal_zero,zero_mul,add_zero]
  congr 3;ring
end EAC.ResultI.Weighted15.Fan
end
