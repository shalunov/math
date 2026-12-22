module
public import StrictOrdinaryLift16
public import OrdinaryDisplacedBox16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Freeze15 Freeze15.Rows
variable {n d:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
def realInput (f:Vec d→L[ℂ]Vec n):WeightCone d→ₗ[ℝ]WeightCone n where
  toFun u:=realVector (f (liftWeight u))
  map_add' u v:=by
    have e:liftWeight (u+v)=liftWeight u+liftWeight v:=by ext i;simp [liftWeight]
    rw [e,map_add];ext i;simp [realVector]
  map_smul' t u:=by
    have e:liftWeight (t•u)=(t:ℂ)•liftWeight u:=by ext i;simp [liftWeight,smul_eq_mul]
    rw [e,map_smul];ext i;simp [realVector,smul_eq_mul,Complex.mul_re]

def OrdinaryLift.D (L:OrdinaryLift V W X):WeightCone 2→ₗ[ℝ]WeightCone n:=
  realInput (fderiv ℂ (L.S∘boundaryInclusion 2) (imagCenter L.v))

/-- The kernel direction of the displacement is the actual real derivative
of the original physical chart on real inputs, not an arbitrary lift of
the additive normals. The full holomorphic H-block annihilates it. -/
theorem OrdinaryLift.project_D (L:OrdinaryLift V W X)
    (B:FullBlock L.physical (center L.v)):
    (∀v,realRows L.A (L.D v)=v) ∧ (∀v,realRows B.L (L.D v)=0) ∧
      realRows B.L (realVector (L.S (center L.v)))=0:=by
  let b:=imagCenter L.v
  let s:=L.S∘boundaryInclusion 2
  have ls:AnalyticAt ℂ L.S (boundaryInclusion 2 b):=L.hol
  have ds:AnalyticAt ℂ s b:=ls.comp ((boundaryInclusion 2).analyticAt b)
  have sc:∀ᶠz in 𝓝 (center L.v),z 0≠0→L.S z=z 0^L.m • L.physical z:=by
    filter_upwards [] with z;intro nz;dsimp only [OrdinaryLift.physical]
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ nz),one_smul]
  have kills:∀ᶠv in 𝓝 b,integralRows B.L (s v)=0:=by
    have all:=Filter.eventually_all.mpr (fun i=>regular_kills_lead L.physical L.S b L.m L.pos L.hol sc _ (B.regular i))
    filter_upwards [all] with v h;rw [integralRows_apply];exact funext h
  let P:=(integralRows L.A).toContinuousLinearMap
  let H:=(integralRows B.L).toContinuousLinearMap
  have p:P ∘ s =ᶠ[𝓝 b]id:=by
    filter_upwards [((boundaryInclusion 2).continuous.continuousAt.tendsto (x:=b)).eventually L.coord] with v eq
    change integralRows L.A (L.S (boundaryInclusion 2 v))=v;rw [integralRows_apply,eq];exact funext (boundaryInclusion_tail v)
  have q:H ∘ s =ᶠ[𝓝 b] fun _=>0:=kills
  have dp:=((P.hasFDerivAt.comp b ds.differentiableAt.hasFDerivAt).congr_of_eventuallyEq p.symm).unique (hasFDerivAt_id b)
  have dh:=((H.hasFDerivAt.comp b ds.differentiableAt.hasFDerivAt).congr_of_eventuallyEq q.symm).unique (hasFDerivAt_const (𝕜:=ℂ) (0:Vec B.h) b)
  have eqp (v:Vec 2):integralRows L.A (fderiv ℂ s b v)=v:=congrArg (fun D:Vec 2→L[ℂ]Vec 2=>D v) dp
  have eqh (v:Vec 2):integralRows B.L (fderiv ℂ s b v)=0:=congrArg (fun D:Vec 2→L[ℂ]Vec B.h=>D v) dh
  refine ⟨fun v=>?_,fun v=>?_,?_⟩
  · change realRows L.A (realVector _)=_;rw [Ordinary16.rows_re,eqp];rfl
  · change realRows B.L (realVector _)=_;rw [Ordinary16.rows_re,eqh];rfl
  · rw [Ordinary16.rows_re];change realVector (integralRows B.L (s b))=_
    rw [kills.self_of_nhds];rfl

/-- Actual real projection onto the old top flat, with the displayed
graph derivative as its precise kernel. -/
theorem OrdinaryLift.displacing_projection (L:OrdinaryLift V W X)
    (B:FullBlock L.physical (center L.v)):
    ∃N:WeightCone n→L[ℝ](realRows L.A).ker,
      (∀x,(N x).val=x-L.D (realRows L.A x)) ∧
      N.ker=L.D.range ∧ (∀x,realRows B.L (N x).val=realRows B.L x) ∧
      ∀x:(realRows L.A).ker,N x.val=x:=by
  obtain ⟨split,kill,_⟩:=L.project_D B
  let F:WeightCone n→ₗ[ℝ]WeightCone n:=LinearMap.id-L.D.comp (realRows L.A)
  let N:=F.codRestrict (realRows L.A).ker (fun x=>by
    change realRows L.A (x-L.D (realRows L.A x))=0;rw [map_sub,split,sub_self])
  refine ⟨N.toContinuousLinearMap,fun x=>rfl,?_,fun x=>?_,fun x=>?_⟩
  · ext x
    change (N x=0)↔_
    constructor
    · intro h;refine ⟨realRows L.A x,?_⟩
      have e:=congrArg Subtype.val h;change x-L.D (realRows L.A x)=0 at e
      exact (sub_eq_zero.mp e).symm
    · rintro ⟨u,rfl⟩;apply Subtype.ext;change L.D u-L.D (realRows L.A (L.D u))=0;rw [split,sub_self]
  · change realRows B.L (x-L.D (realRows L.A x))=_
    rw [map_sub,kill,sub_zero]
  · apply Subtype.ext;change x.val-L.D (realRows L.A x.val)=_
    rw [show realRows L.A x.val=0 from x.property,map_zero,sub_zero]
end EAC.ResultI.StrictCone.OrdLift16
end
