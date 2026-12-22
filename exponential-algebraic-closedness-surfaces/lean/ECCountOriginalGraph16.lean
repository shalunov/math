module
public import ECCountPhysicalLanding16
public import StrictReturnedGraph15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Asymptotics
namespace EAC.ResultI.StrictCone.OrdLift16
open EAC.ResultI.Count HP Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
open Phase15 Freeze15 Freeze15.Hol Freeze15.Rows FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}

def packArgs (p:ℕ):(ℂ×Vec p)→L[ℂ]Vec (p+1):=(Fin.consEquivL ℂ (fun _:Fin (p+1)=>ℂ)).toContinuousLinearMap
theorem pack_apply {p:ℕ}(s:ℂ)(v:Vec p):packArgs p (s,v)=Fin.cons s v:=rfl
theorem pack_zero {p:ℕ}(v:Vec p):packArgs p (0,v)=boundaryInclusion p v:=by
  funext i;cases i using Fin.cases <;>simp [pack_apply,Fin.cons_zero,Fin.cons_succ]
theorem pack_un {p:ℕ}(v:Vec (p+1)):packArgs p (v 0,Fin.tail v)=v:=Fin.cons_self_tail v
def CoordinatesAt.sourceNumer (C:CoordinatesAt F b):ℂ×Vec 2→Vec (n-B.h):=C.numer∘packArgs 2
def CoordinatesAt.projPhysical (C:CoordinatesAt F b)(z:ℂ×Vec 2):Vec (n-B.h):=addMap F.S (L.physical (C.G (packArgs 2 z)))
theorem CoordinatesAt.source_jac (C:CoordinatesAt F b)(an:AnalyticAt ℂ L.S (center b)):
    AnalyticAt ℂ C.sourceNumer (0,imagCenter C.v) ∧baseJac C.sourceNumer (0,imagCenter C.v)=fderiv ℂ C.res (imagCenter C.v):=by
  have aa:AnalyticAt ℂ C.sourceNumer (0,imagCenter C.v):=(C.numer_an an).comp_of_eq ((packArgs 2).analyticAt _) (pack_zero _)
  have eq:C.res=C.sourceNumer∘(ContinuousLinearMap.inr ℂ ℂ (Vec 2)):=by
    funext z;change C.numer (boundaryInclusion 2 z)=C.numer (packArgs 2 (0,z));rw [pack_zero]
  refine ⟨aa,?_⟩
  rw [eq];exact (aa.differentiableAt.hasFDerivAt.comp _ (ContinuousLinearMap.inr ℂ ℂ (Vec 2)).hasFDerivAt).fderiv.symm
theorem CoordinatesAt.source_physical (C:CoordinatesAt F b):
    ∀ᶠz in 𝓝 ((0:ℂ),imagCenter C.v),C.projPhysical z=(z.1^L.m)⁻¹ • C.sourceNumer z:=by
  have ct:Tendsto (packArgs 2) (𝓝 ((0:ℂ),imagCenter C.v)) (𝓝 (center C.v)):=by
    change Tendsto _ _ (𝓝 (boundaryInclusion 2 (imagCenter C.v)));rw [←pack_zero];exact (packArgs 2).continuous.continuousAt.tendsto
  filter_upwards [ct.eventually C.right] with z right
  change addMap F.S (((C.G (packArgs 2 z) 0)^L.m)⁻¹ • L.S (C.G (packArgs 2 z)))=_
  rw [right.2,←integralRows_apply,map_smul];rfl

namespace OrdinaryPath
variable (T:OrdinaryPath C Γ)
def times (R:ℕ→ℝ)(j:ℕ):ℂ:=T.arc (R j) 0
def tails (R:ℕ→ℝ)(j:ℕ):Vec 2:=Fin.tail (T.arc (R j))
def radii (R:ℕ→ℝ)(j:ℕ):ℂ:=(T.times R j)^L.m
def perturb (R:ℕ→ℝ)(j:ℕ)(z:Vec 2):Vec 3:=packArgs 2 (T.times R j,T.tails R j+T.radii R j • z)

theorem actual_scales (R:ℕ→ℝ)(rt:Tendsto R atTop atTop):
    Tendsto (T.times R) atTop (𝓝 0) ∧ Tendsto (T.tails R) atTop (𝓝 (imagCenter C.v)) ∧
    Tendsto (T.radii R) atTop (𝓝 0) ∧∀ᶠj in atTop,T.times R j≠0∧T.radii R j≠0:=by
  have conv:=T.near.comp rt
  have ht:Tendsto (T.times R) atTop (𝓝 0):=tendsto_pi_nhds.mp conv 0
  refine ⟨ht,tendsto_pi_nhds.mpr (fun i=>tendsto_pi_nhds.mp conv i.succ),?_,?_⟩
  · change Tendsto (fun j=>(T.times R j)^L.m) atTop (𝓝 0);simpa only [zero_pow L.pos.ne'] using ht.pow L.m
  filter_upwards [rt.eventually T.clock,rt.eventually_gt_atTop 0] with j eq pos
  have nz:T.times R j≠0:=by dsimp only [times];rw [eq];exact inv_ne_zero (by exact_mod_cast pos.ne')
  exact ⟨nz,pow_ne_zero _ nz⟩
theorem physical_window_graph (an:AnalyticAt ℂ L.S (center b))(R:ℕ→ℝ)(rt:Tendsto R atTop atTop)
    (θ:Tor (n-B.h))(ph:Tendsto (fun j=>angle (fun i=>(T.physicalAt (R j) i).im)) atTop (𝓝 θ))
    (K:Set (Vec 2))(cp:IsCompact K):
    TendstoUniformlyOn (fun j z=>expo (addMap F.S (L.physical (C.G (T.perturb R j z)))-realTranslation (T.physicalAt (R j))))
      (fun z i=>Phase15.scale θ i*Complex.exp (fderiv ℂ C.res (imagCenter C.v) z i)) atTop K:=by
  obtain ⟨ht,hb,he,nz⟩:=T.actual_scales R rt
  obtain ⟨a,jac⟩:=C.source_jac an
  have mid(j):C.projPhysical (T.times R j,T.tails R j)=T.physicalAt (R j):=by
    unfold CoordinatesAt.projPhysical times tails;rw [pack_un];rfl
  have out:=scaled_graph_return C.sourceNumer (imagCenter C.v) a (T.times R) (T.radii R) (T.tails R) ht he (nz.mono (fun _ h=>h.2)) hb C.projPhysical
    (C.source_physical.mono (fun z hz j eq _=>by rw [hz,eq];rfl)) θ (by simpa only [mid] using ph) K cp
  rw [jac] at out
  change TendstoUniformlyOn (fun j z=>expo (C.projPhysical (T.times R j,T.tails R j+T.radii R j • z)-realTranslation (T.physicalAt (R j)))) _ atTop K
  simpa only [mid] using out
end OrdinaryPath
end EAC.ResultI.StrictCone.OrdLift16
end


