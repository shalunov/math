module
public import StrictNestedResidualFrame16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Freeze15 Freeze15.Rows
variable {n h:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
def OrdinaryLift.DAt (L:OrdinaryLift V W X) (v:WeightCone 2):WeightCone 2→ₗ[ℝ]WeightCone n:=
  realInput (fderiv ℂ (L.S∘boundaryInclusion 2) (imagCenter v))

theorem OrdinaryLift.local_split (L:OrdinaryLift V W X) (B:FullBlock L.physical (center L.v)):
    ∀ᶠv in 𝓝 L.v,(∀u,realRows L.A (L.DAt v u)=u) ∧ (∀u,realRows B.L (L.DAt v u)=0) ∧
      realRows B.L (L.leading v)=0:=by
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
  have pass:Tendsto (imagCenter (d:=2)) (𝓝 L.v) (𝓝 b):=(analytic_imagCenter L.v).continuousAt
  filter_upwards [pass.eventually ds.eventually_analyticAt,pass.eventually p.eventually_nhds,
      pass.eventually q.eventually_nhds] with v dv pv qv
  change P∘s =ᶠ[𝓝 (imagCenter v)] id at pv
  change H∘s =ᶠ[𝓝 (imagCenter v)] (fun _=>0) at qv
  clear p q kills ds
  have dp:=((P.hasFDerivAt.comp (imagCenter v) dv.differentiableAt.hasFDerivAt).congr_of_eventuallyEq pv.symm).unique (hasFDerivAt_id (imagCenter v))
  have dh:=((H.hasFDerivAt.comp (imagCenter v) dv.differentiableAt.hasFDerivAt).congr_of_eventuallyEq qv.symm).unique (hasFDerivAt_const (𝕜:=ℂ) (0:Vec B.h) (imagCenter v))
  have eqp (u:Vec 2):integralRows L.A (fderiv ℂ s (imagCenter v) u)=u:=congrArg (fun D:Vec 2→L[ℂ]Vec 2=>D u) dp
  have eqh (u:Vec 2):integralRows B.L (fderiv ℂ s (imagCenter v) u)=0:=congrArg (fun D:Vec 2→L[ℂ]Vec B.h=>D u) dh
  refine ⟨fun v=>?_,fun v=>?_,?_⟩
  · change realRows L.A (realVector _)=_;rw [Ordinary16.rows_re,eqp];rfl
  · change realRows B.L (realVector _)=_;rw [Ordinary16.rows_re,eqh];rfl
  · change realRows B.L (realVector (s (imagCenter v)))=0;rw [Ordinary16.rows_re,show integralRows B.L (s (imagCenter v))=0 from qv.self_of_nhds];rfl

theorem split_projection (A:Rows 2 n) (H:Rows h n) (D:WeightCone 2→ₗ[ℝ]WeightCone n)
    (split:∀v,realRows A (D v)=v) (kill:∀v,realRows H (D v)=0):
    ∃N:WeightCone n→L[ℝ](realRows A).ker,
      (∀x,(N x).val=x-D (realRows A x)) ∧ N.ker=D.range ∧
      (∀x,realRows H (N x).val=realRows H x) ∧ ∀x:(realRows A).ker,N x.val=x:=by
  let F:WeightCone n→ₗ[ℝ]WeightCone n:=LinearMap.id-D.comp (realRows A)
  let N:=F.codRestrict (realRows A).ker (fun x=>by
    change realRows A (x-D (realRows A x))=0;rw [map_sub,split,sub_self])
  refine ⟨N.toContinuousLinearMap,fun x=>rfl,?_,fun x=>?_,fun x=>?_⟩
  · ext x
    change (N x=0)↔_
    constructor
    · intro h;refine ⟨realRows A x,?_⟩
      have e:=congrArg Subtype.val h;change x-D (realRows A x)=0 at e
      exact (sub_eq_zero.mp e).symm
    · rintro ⟨u,rfl⟩;apply Subtype.ext;change D u-D (realRows A (D u))=0;rw [split,sub_self]
  · change realRows H (x-D (realRows A x))=_
    rw [map_sub,kill,sub_zero]
  · apply Subtype.ext;change x.val-D (realRows A x.val)=_
    rw [show realRows A x.val=0 from x.property,map_zero,sub_zero]
end EAC.ResultI.StrictCone.OrdLift16
end
