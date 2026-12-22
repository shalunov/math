module
public import ECCountIsolatedBox16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.StrictCone.OrdLift16.OrdinaryPath
open EAC.ResultI.Count HP Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14 Phase15
open EAC.ResultI.StrictCone.Freeze15 EAC.ResultI.StrictCone.Freeze15.Rows
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}(T:OrdinaryPath C Γ)
def sourceX (R:ℕ→ℝ)(j:ℕ)(z:Vec 2):Vec n:=L.physical (C.G (T.perturb R j z))
def anchor (R:ℕ→ℝ)(j:ℕ):Vec 2:=(T.radii R j)⁻¹ • T.tails R j
def sourceRead (R:ℕ→ℝ)(j:ℕ)(x:Vec n):Vec 2:=F.pick C.e x-T.anchor R j
theorem sourceRead_cont (R:ℕ→ℝ)(j:ℕ):Continuous (T.sourceRead R j):=(F.pick C.e).continuous.sub continuous_const
theorem source_chart (R:ℕ→ℝ)(rt:Tendsto R atTop atTop)(K:Set (Vec 2))(kc:IsCompact K)
    (an:AnalyticAt ℂ L.S (center b))(P:MvPolynomial (Fin n) ℂ)
    (nz:∀ᶠs in 𝓝 (center C.v),s 0≠0→eval (L.physical (C.G s)) P≠0)
    (guard:∀g:Vec 2→Vec n,∀v,AnalyticAt ℂ g v→Function.Injective (fderiv ℂ g v)→
      (∀ᶠz in 𝓝 v,g z∈addClosure V)→eval (g v) P≠0→Exhausts (addClosure V) g v):
    ∀ᶠ j in atTop,∀z∈K,AnalyticAt ℂ (T.sourceX R j) z ∧
      T.sourceX R j z∈addClosure V ∧T.sourceRead R j (T.sourceX R j z)=z ∧
      ∀ᶠy in 𝓝 (T.sourceX R j z),y∈addClosure V→T.sourceX R j (T.sourceRead R j y)=y:=by
  have numer:AnalyticAt ℂ (L.S∘C.G) (center C.v):=an.comp_of_eq C.analyticG C.atv
  have un:=uniform_pred _ _ K (T.collapse R rt K kc) (numer.eventually_analyticAt.and ((C.right.and (C.physical.and nz)).eventually_nhds))
  filter_upwards [un,(T.actual_scales R rt).2.2.2] with j ok jn z zk
  let p:=T.perturb R j
  have linear:AnalyticAt ℂ (fun z₁:Vec 2=>T.radii R j • z₁) z:=((T.radii R j) • ContinuousLinearMap.id ℂ (Vec 2)).analyticAt z
  have ap:AnalyticAt ℂ p z:=(packArgs 2).analyticAt _ |>.comp (analyticAt_const.prod (analyticAt_const.add linear))
  have hloc:=ap.continuousAt.tendsto.eventually (ok z zk).2
  have scale:∀ᶠz' in 𝓝 z,T.sourceX R j z'=(T.radii R j)⁻¹ • (L.S∘C.G) (p z'):=hloc.mono (fun z' h=>by
    unfold sourceX OrdinaryLift.physical;rw [h.1.2];rfl)
  have a0:AnalyticAt ℂ (fun z₁=>(T.radii R j)⁻¹ • (L.S∘C.G) (p z₁)) z:=(((T.radii R j)⁻¹ • ContinuousLinearMap.id ℂ (Vec n)).analyticAt _).comp ((ok _ zk).1.comp ap)
  have ax:AnalyticAt ℂ (T.sourceX R j) z:=a0.congr (scale.mono (fun _ e=>e.symm))
  have hit:∀ᶠz' in 𝓝 z,T.sourceX R j z'∈addClosure V:=hloc.mono fun _ h=>(h.2.1 jn.1).1
  have left: (T.sourceRead R j∘T.sourceX R j)=ᶠ[𝓝 z]id:=hloc.mono (fun z' h=>by
    change F.pick C.e (L.physical (C.G (p z')))-T.anchor R j=z'
    rw [(h.2.1 jn.1).2]
    change (T.radii R j)⁻¹ • (T.tails R j+T.radii R j • z')-_ = _
    simp [anchor,smul_add,smul_smul,jn.2])
  have inj:Function.Injective (fderiv ℂ (T.sourceX R j) z):=by
    have cr:DifferentiableAt ℂ (T.sourceRead R j) (T.sourceX R j z):=(F.pick C.e).differentiableAt.sub (differentiableAt_const _)
    have ch:=left.fderiv_eq (𝕜:=ℂ);rw [fderiv_comp z cr ax.differentiableAt,fderiv_id] at ch
    intro u v eq;simpa only [ContinuousLinearMap.id_apply] using (congrArg (fun A:Vec 2→L[ℂ]Vec 2=>A u) ch).symm.trans ((congrArg (fderiv ℂ (T.sourceRead R j) _) eq).trans (congrArg (fun A:Vec 2→L[ℂ]Vec 2=>A v) ch))
  obtain ⟨s,cs,sv,full⟩:=guard _ z ax inj hit ((hloc.self_of_nhds.2.2) jn.1)
  refine ⟨ax,hit.self_of_nhds,left.self_of_nhds,?_⟩
  filter_upwards [full,(sv ▸ cs.tendsto).eventually left] with y ey read sy
  have e:=ey sy
  change T.sourceRead R j (T.sourceX R j (s y))=s y at read
  simpa only [e] using (congrArg (T.sourceX R j) read).trans e
end EAC.ResultI.StrictCone.OrdLift16.OrdinaryPath
end





