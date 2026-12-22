module
public import OrdinarySlabSlices16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {n d e:ℕ}{W:Set (Point n)}{L:Layout W d}
theorem lintegral_timePair (H:Vec (e+1)→ℝ≥0∞)(hm:AEMeasurable H volume):
    (∫⁻z,H z)=∫⁻t:ℂ,∫⁻u:Vec e,H (timePair t u):=by
  let E:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (e+1)=>ℂ) 0
  have mp:MeasurePreserving E.symm (volume.prod volume) volume:=(volume_preserving_piFinSuccAbove (fun _:Fin (e+1)=>ℂ) 0).symm
  have eq (p:ℂ×Vec e):E.symm p=timePair p.1 p.2:=by
    simp [E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,timePair]
  have am:=hm.comp_quasiMeasurePreserving mp.quasiMeasurePreserving
  calc _=∫⁻w:ℂ×Vec e,H (E.symm w):=(mp.lintegral_comp_emb E.symm.measurableEmbedding H).symm
       _=∫⁻t:ℂ,∫⁻u:Vec e,H (E.symm (t,u)):=lintegral_prod _ am
       _=_:=by simp only [eq]
theorem Catalogue.slab_mass (C:Catalogue L)(S:Set (Vec n))(A:Rows 2 n)(i:Occupied C.occ)(jp:i.val.2.val.range=(realRows A).ker)
    (v:WeightCone n)(K:Set (Vec (n+1)))(kc:IsCompact K)(cone:∀x∈S,∀a:ℂ,a≠0→a • x∈S)
    (T:TraceBank (cylinder S) (cylinderLinear (integralRows A).toContinuousLinearMap))(ε:ℝ):
    (∫⁻t,∫⁻u,sliceTrace S A v K (fun z=>ENNReal.ofReal (C.coefficient i (commonQ C A i) ε z)) t u)≤
    measureRow C A (timeShear v) T ε (projRow 0) (quarter (n+1) '' K):=by
  let Q:=commonQ C A i
  let R:=timeShear v
  let P:=cellFrame A C R (projRow 0) i
  let π:=cylinderLinear (integralRows A).toContinuousLinearMap
  let F:=C.cylinderDensity i Q (cx R) P ε
  let H:=frameTrace (cylinder S) π (mask K F)
  have cm:∀q:ℂ,q≠0→∀z∈cylinder S,q • z∈cylinder S:=fun q h z hz=>cone (tailVec z) hz q h
  have p_eq:⇑π=cylProjection (addMap A):=by
    funext z;rw [show π z=cylProjection (integralRows A).toContinuousLinearMap z from cylinderLinear_apply ..]
    exact congrArg (timePair (z 0)) (integralRows_apply ..)
  have eq(t:ℂ)(u:Vec 2):H (timePair t u)=sliceTrace S A v K (fun z=>ENNReal.ofReal (C.coefficient i Q ε z)) t u:=by
    dsimp only [H];rw [p_eq];exact actual_mass_slice S C A i jp v K ε t u
  have am:AEMeasurable H volume:=by
    apply frameTrace_meas
    · intro u g h gh;dsimp only [mask,F];rw [gh.self_of_nhds,C.cylinderDensity_local i Q (cx R) P ε u g h gh]
    · intro Z k j;let a:Z.Index:=⟨k,j⟩
      apply ((C.cylinderDensity_meas i Q (cx R) P ε Z k j).indicator (Z.piece_meas kc.measurableSet a)).congr
      apply (ae_restrict_iff' (Z.measurable k)).mpr (ae_of_all _ ?_);intro x hx
      by_cases hz:Z.g k j x∈K <;>simp [F,TraceBank.piece,mask,a,hx,hz]
  calc _=∫⁻z,H z:=by rw [lintegral_timePair H am];simp_rw [eq];rfl
       _=T.graphMeasure F K:=(T.graphMeasure_canonical F (C.cylinderDensity_local i Q (cx R) P ε) (C.cylinderDensity_meas i Q (cx R) P ε T) K kc.measurableSet).symm
       _=T.graphMeasure (C.cylinderDensity i Q (phase R) P ε) (quarter (n+1) '' K):=(C.quarter_mass i Q R P ε T cm K kc).symm
       _≤_:=by
         unfold measureRow Catalogue.component;rw [Measure.coe_finsetSum,Finset.sum_apply];exact Finset.single_le_sum (f:=fun j:Occupied C.occ=>T.graphMeasure (C.cylinderDensity j (commonQ C A j) (phase R) (cellFrame A C R (projRow 0) j) ε) (quarter (n+1) '' K)) (fun _ _=>bot_le) (Finset.mem_univ i)
end EAC.ResultI.StrictCone.Newton16
end
