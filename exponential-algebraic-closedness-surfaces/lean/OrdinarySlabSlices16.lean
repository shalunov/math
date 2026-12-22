module
public import OrdinaryRotatedMass16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {n d e:ℕ}{W:Set (Point n)}{L:Layout W d}
theorem cx_timeShear (v:WeightCone n):cx (timeShear v)=displacedLinear (liftWeight v):=by
  apply cx_unique;intro u;rw [cx_lift];funext k
  change (((u k.succ+v k*u 0):ℝ):ℂ)=(u k.succ:ℂ)+(v k:ℂ)*(u 0:ℂ)
  push_cast;rfl
theorem frame_lift_det (C:Catalogue L)(A:Rows 2 n)(i:Occupied C.occ)(jp:i.val.2.val.range=(realRows A).ker)(v:WeightCone n)
    (g:Vec 2→Vec n)(t:ℂ)(u:Vec 2)(an:AnalyticAt ℂ g u):
    detDensity (cellFrame A C (timeShear v) (projRow 0) i ∘ liftedSheet g) (timePair t u)=detDensity (addMap A ∘ g) u:=by
  let T:Branch (n+1) 2:=(realRows A).comp (timeShear v)
  let p:Fin 2→Normal14.BP (n+1):=fun j=>Fan.linearPoly (normalRow T j)
  have eq:Weighted15.projected (Fin.cons (X 0) p) (liftedSheet g)=cellFrame A C (timeShear v) (projRow 0) i ∘ liftedSheet g:=by
    rw [cellFrame,chosen_projected _ _ _ jp];funext y j;refine Fin.cases ?_ (fun k=>?_) j
    · change eval _ (X 0)=_;rw [eval_X];rfl
    · change eval _ (Fan.linearPoly _) = _;rw [Fan.linearPoly_eval];rfl
  have eq₂:Weighted15.projected (fun j=>slicePoly t (p j)) g=fun x=>addMap A (g x)+t • integralRows A (liftWeight v):=by
    funext y j;change eval _ (slicePoly t (p j))=_
    rw [eval_slice];dsimp only [p];rw [Fan.linearPoly_eval]
    change cx ((realRows A).comp (timeShear v)) (timePair t (g y)) j=_
    rw [cx_comp,cx_rows,cx_timeShear];change integralRows A (displacedLinear _ _) j=_
    rw [displacedLinear_at,map_add,map_smul,←integralRows_apply]
  have der:fderiv ℂ (Weighted15.projected (fun j=>slicePoly t (p j)) g) u=fderiv ℂ (addMap A ∘ g) u:=by
    rw [eq₂];exact fderiv_add_const (𝕜:=ℂ) (c:=t • integralRows A (liftWeight v))
  have h:=polyDet_time p g t u an
  simp only [polyDet,eq,der] at h;exact congrArg (fun z:ℂ=>ENNReal.ofReal ‖z‖) h
theorem actual_mass_slice (S:Set (Vec n))(C:Catalogue L)(A:Rows 2 n)(i:Occupied C.occ)(jp:i.val.2.val.range=(realRows A).ker)
    (v:WeightCone n)(K:Set (Vec (n+1)))(ε:ℝ)(t:ℂ)(u:Vec 2):
    frameTrace (cylinder S) (cylProjection (addMap A)) (mask K (C.cylinderDensity i (commonQ C A i) (cx (timeShear v)) (cellFrame A C (timeShear v) (projRow 0) i) ε)) (timePair t u)=
    sliceTrace S A v K (fun z=>ENNReal.ofReal (C.coefficient i (commonQ C A i) ε z)) t u:=by
  by_cases yes:Nonempty (FiberFrame S (addMap A) u)
  · let F:=Classical.choice yes
    unfold sliceTrace
    rw [frameTrace_eq _ ?_ (F.liftTime t),frameTrace_eq _ ?_ F]
    · change (∑ j:F.J,mask K _ (liftedSheet (F.g j)) (timePair t u))=_
      apply Finset.sum_congr rfl;intro j _
      change mask K _ (liftedSheet (F.g j)) _=_
      simp only [mask,liftedSheet,timePair_zero,tail_timePair,Set.mem_preimage,Catalogue.cylinderDensity]
      rw [cx_timeShear,displacedLinear_at]
      change (if _ then _*detDensity (_ ∘ liftedSheet (F.g j)) _^2 else _)=_
      rw [frame_lift_det C A i jp v _ _ _ (F.good.self_of_nhds.1 j)]
      all_goals rfl
    · intro y g h eq;unfold mask;rw [eq.self_of_nhds]
      simp only [detDensity,(eq.fun_comp (addMap A)).fderiv_eq,eq.self_of_nhds]
    · intro y g h eq;unfold mask;rw [eq.self_of_nhds,C.cylinderDensity_local _ _ _ _ _ _ _ _ eq]
  · have no:¬Nonempty (FiberFrame (cylinder S) (cylProjection (addMap A)) (timePair t u)):=fun ⟨G⟩=>yes ⟨G.sliceTime⟩
    simp [sliceTrace,frameTrace,yes,no]
end EAC.ResultI.StrictCone.Newton16
end
