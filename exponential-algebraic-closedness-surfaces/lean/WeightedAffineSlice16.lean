module
public import WeightedMultiplicityComparison16
public import WeightedParametricTail16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
namespace AffineSlice
abbrev Frame:=Plane≃L[ℂ]Plane
def equation (e:Frame)(z:ℂ)(x:Plane):ℂ:=readProjection e x-z
def graph (e:Frame)(z u:ℂ):Plane:=e (z,u)
def back (e:Frame)(p:Plane):ℂ:=(e.symm p).2
theorem analytic (e:Frame)(z:ℂ)(q:Plane):AnalyticAt ℂ (equation e z) q:=((readProjection e).analyticAt q).sub analyticAt_const
theorem ana_graph (e:Frame)(z u:ℂ):AnalyticAt ℂ (graph e z) u:=(e.analyticAt _).comp (analyticAt_const.prod analyticAt_id)
theorem deriv_graph (e:Frame)(z u:ℂ):deriv (graph e z) u=e (0,1):=(e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_const u z).prodMk (hasDerivAt_id u))).deriv
theorem go (e:Frame)(z u:ℂ):equation e z (graph e z u)=0 ∧back e (graph e z u)=u:=by
  change (e.symm (e (z,u))).1-z=0 ∧(e.symm (e (z,u))).2=u;simp
theorem returns (e:Frame)(z:ℂ){q:Plane}(fq:equation e z q=0):graph e z (back e q)=q:=by
  have a:(e.symm q).1=z:=sub_eq_zero.mp fq;change e (z,(e.symm q).2)=q;rw [←a,Prod.mk.eta,e.apply_symm_apply]
theorem aff_non (e:Frame)(z:ℂ)(q:Plane):¬equation e z=ᶠ[𝓝 q]0:=by
  intro same
  have d:=same.fderiv_eq (𝕜:=ℂ)
  have u: fderiv ℂ (equation e z) q=readProjection e:=((readProjection e).hasFDerivAt.sub_const z).fderiv
  rw [u] at d;simp only [Pi.zero_def,fderiv_const] at d
  have bad:=congrArg (fun L:Plane→L[ℂ]ℂ=>L (e (1,0))) d
  simpa [readProjection] using bad
theorem smooth (e:Frame)(z:ℂ){q:Plane}(fq:equation e z q=0):smoothGerm (equation e z) q:=
  ⟨graph e z,back e,returns e z fq,ana_graph ..,analyticAt_snd.comp (e.symm.analyticAt _),.of_forall (go e z),.of_forall fun _ fx=>returns e z fx⟩
theorem full_order (e:Frame)(z:ℂ){q:Plane}{G:Plane→ℂ}(ag:AnalyticAt ℂ G q)(fq:equation e z q=0):
    fullMass (equation e z) G q=(analyticOrderAt (G∘graph e z) (back e q)).toNat:=by
  let A:FullPointNormalization (equation e z) q:=(full_point_normalization (analytic ..) fq (aff_non e z q)).some
  rw [fullMass_eq A ag]
  exact A.toPointNormalization.smooth_mass_eq _ _ (analyticAt_snd.comp (e.symm.analyticAt _))
    (.of_forall fun _ f=>returns e z f) _ (ag.comp_of_eq (ana_graph ..) (returns e z fq))
theorem slice_area (e:Frame)(z:ℂ){U E:Set Plane}(op:IsOpen U)(em:MeasurableSet E)(B:PatchBank (equation e z) (regularCurve (equation e z) U)):
    B.area E=ENNReal.ofReal (‖e (0,1)‖^2)*volume ((graph e z) ⁻¹' (U∩E)):=by
  let T:=(graph e z) ⁻¹' (U∩E)
  have ca:Continuous (graph e z):=continuous_iff_continuousAt.mpr (fun u=>(ana_graph ..).continuousAt)
  have tm:MeasurableSet T:=ca.measurable (op.measurableSet.inter em)
  have inj:Injective (graph e z):=fun _ _ h=>congrArg Prod.snd (e.injective h)
  have into:MapsTo (graph e z) T (regularCurve (equation e z) U):=fun u um=>⟨um.1,(go e z u).1,smooth _ _ (go e z u).1⟩
  have image:(graph e z '' T)=E∩regularCurve (equation e z) U:=by
    ext p;constructor
    · rintro ⟨u,um,rfl⟩;exact ⟨um.2,into um⟩
    · intro pm;refine ⟨back e p,?_,returns e z pm.2.2.1⟩;change graph e z (back e p)∈U∩E
      rw [returns e z pm.2.2.1];exact ⟨pm.2.1,pm.1⟩
  have eq:=B.density_chart (fun _ v=>‖v‖^2) area_weight tm (fun u _=>ana_graph e z u) inj.injOn into (fun u _=>.of_forall fun w=>(go e z w).1)
  have im:MeasurableSet (graph e z '' T):=tm.image_of_continuousOn_injOn ca.continuousOn inj.injOn
  have same:=B.density_on (fun _ v=>‖v‖^2) em im (by rw [image];simp)
  rw [PatchBank.area,same,eq];simp [surfaceIntegrand,deriv_graph,T]
end AffineSlice
end EAC.ResultI.Weighted15.Divisor16
end
