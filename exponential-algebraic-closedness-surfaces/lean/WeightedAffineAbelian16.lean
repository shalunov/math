module
public import WeightedHonestSliceOrder16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
theorem slice_density (e:Frame)(z:ℂ){U:Set Plane}(op:IsOpen U)
    (B:PatchBank (equation e z) (regularCurve (equation e z) U))(L:SurfaceDensity)(wt:AreaWeight L):
    (∫⁻x,ENNReal.ofReal (B.readL L x) ∂B.paramVolume)=∫⁻u in (graph e z) ⁻¹' U,ENNReal.ofReal (L (graph e z u) (e (0,1))):=by
  let T:=(graph e z) ⁻¹' U
  have ca:Continuous (graph e z):=continuous_iff_continuousAt.mpr (fun u=>(ana_graph ..).continuousAt)
  have tm:MeasurableSet T:=ca.measurable op.measurableSet
  have inj:Injective (graph e z):=fun _ _ h=>congrArg Prod.snd (e.injective h)
  have into:MapsTo (graph e z) T (regularCurve (equation e z) U):=fun u um=>⟨um,(go e z u).1,smooth _ _ (go e z u).1⟩
  have image:(graph e z '' T)=regularCurve (equation e z) U:=by
    ext p;constructor
    · rintro ⟨u,um,rfl⟩;exact into um
    · intro m;refine ⟨back e p,?_,returns e z m.2.1⟩;change graph e z (back e p)∈U;rw [returns e z m.2.1];exact m.1
  have im:MeasurableSet (graph e z '' T):=tm.image_of_continuousOn_injOn ca.continuousOn inj.injOn
  have same:=B.density_on L MeasurableSet.univ im (by rw [image];simp)
  have eq:=B.density_chart L wt tm (fun u _=>ana_graph e z u) inj.injOn into (fun u _=>.of_forall fun v=>(go e z v).1)
  rw [B.total_action,same,eq];simp [surfaceIntegrand,deriv_graph,T]
theorem integrated_density (e:Frame){U:Set Plane}(op:IsOpen U)
    (B:∀z,PatchBank (equation e z) (regularCurve (equation e z) U))(L:SurfaceDensity)(wt:AreaWeight L)
    (lm:Measurable (fun x=>L x (e (0,1)))):
    let slice:=fun z=>∫⁻x,ENNReal.ofReal ((B z).readL L x) ∂(B z).paramVolume
    Measurable slice ∧ (∫⁻z,slice z)=
      ENNReal.ofReal |LinearMap.det ((e.restrictScalars ℝ).symm:Plane→ₗ[ℝ]Plane)| *
        ∫⁻x in U,ENNReal.ofReal (L x (e (0,1))):=by
  intro slice
  let J:Plane→ℝ≥0∞:=U.indicator fun x=>ENNReal.ofReal (L x (e (0,1)))
  have jm:Measurable J:=(ENNReal.measurable_ofReal.comp lm).indicator op.measurableSet
  have eq:slice=fun z=>∫⁻u,J (e (z,u)):=by
    funext z;rw [show slice z= _ from slice_density e z op (B z) L wt]
    let T:=(graph e z) ⁻¹' U
    have tm:MeasurableSet T:=((continuous_iff_continuousAt.mpr (fun u=>(ana_graph e z u).continuousAt)).measurable) op.measurableSet
    rw [←lintegral_indicator tm];apply lintegral_congr;intro u
    by_cases m:graph e z u∈U
    · simp only [indicator_of_mem (show u∈T from m),J,show e (z,u)∈U from m,indicator_of_mem];rfl
    · simp only [indicator_of_notMem (show u∉T from m),J,indicator_of_notMem (show e (z,u)∉U from m)]
  let j:=ENNReal.ofReal |LinearMap.det ((e.restrictScalars ℝ).symm:Plane→ₗ[ℝ]Plane)|
  letI : (volume:Measure Plane).IsAddHaarMeasure := by rw [Measure.volume_eq_prod];infer_instance
  have mp:Measure.map e volume=j • (volume:Measure Plane):=by
    ext s ms
    rw [Measure.map_apply e.continuous.measurable ms,Measure.smul_apply]
    exact (volume:Measure Plane).addHaar_preimage_continuousLinearEquiv (e.restrictScalars ℝ) s
  rw [eq];refine ⟨(jm.comp e.continuous.measurable).lintegral_prod_right',?_⟩
  rw [←lintegral_prod (fun x=>J (e x)) (jm.comp e.continuous.measurable).aemeasurable,←Measure.volume_eq_prod]
  rw [←lintegral_map jm e.continuous.measurable,mp,lintegral_smul_measure]
  change j*(∫⁻x,J x)=_
  rw [show (∫⁻x,J x)=_ from lintegral_indicator op.measurableSet _]
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
