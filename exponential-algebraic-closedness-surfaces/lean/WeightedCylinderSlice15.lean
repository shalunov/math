module
public import WeightedCylinderJacobian15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n e:ℕ}
/-- Pointwise slicing with both time differentials, including bad base
fibers (zero trace iff neither has a finite inverse frame). -/
theorem trace_time (S:Set (Vec n)) (π:Vec n→Vec e) (p q:Fin e→Normal14.BP (n+1)) (f:Vec (n+1)→ℂ) (t:ℂ) (v:Vec e):
    frameTrace (cylinder S) (cylProjection π) (coeffForm f (Fin.cons (X 0) p) (Fin.cons (X 0) q)) (timePair t v)=
    frameTrace S π (coeffForm (f∘timePair t) (fun i=>slicePoly t (p i)) (fun i=>slicePoly t (q i))) v:=by
  by_cases yes:Nonempty (FiberFrame S π v)
  · let F:=Classical.choice yes
    rw [frameTrace_eq _ (coeffForm_local _ _ _) (F.liftTime t),frameTrace_eq _ (coeffForm_local _ _ _) F]
    apply Finset.sum_congr rfl;intro i _
    change f (timePair t (F.g i v))*polyDet _ (liftedSheet (F.g i)) _*conj (polyDet _ (liftedSheet (F.g i)) _)=_
    rw [polyDet_time p _ t v (F.good.self_of_nhds.1 i),polyDet_time q _ t v (F.good.self_of_nhds.1 i)];rfl
  · have no:¬Nonempty (FiberFrame (cylinder S) (cylProjection π) (timePair t v)):=fun ⟨G⟩=>yes ⟨G.sliceTime⟩
    simp [frameTrace,yes,no]

theorem integral_timePair (H:Vec (e+1)→ℂ) (hi:Integrable H volume):
    (∫v,H v)=∫t:ℂ,∫v:Vec e,H (timePair t v):=by
  let E:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (e+1)=>ℂ) 0
  have mp:= (volume_preserving_piFinSuccAbove (fun _:Fin (e+1)=>ℂ) 0).symm
  have eq (p:ℂ×Vec e):E.symm p=timePair p.1 p.2:=by
    simp [E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,timePair]
  have i:Integrable (fun p:ℂ×Vec e=>H (E.symm p)) (volume.prod volume):=mp.integrable_comp_of_integrable hi
  calc _=∫p:ℂ×Vec e,H (E.symm p):=(mp.integral_comp' H).symm
       _=∫t:ℂ,∫v:Vec e,H (E.symm (t,v)):=integral_prod _ i
       _=_:=by simp only [eq]

theorem cycleCoeff_time (S:Set (Vec n)) (π:Vec n→Vec e) (p q:Fin e→Normal14.BP (n+1)) (f:Vec (n+1)→ℂ)
    (i:Integrable (frameTrace (cylinder S) (cylProjection π) (coeffForm f (Fin.cons (X 0) p) (Fin.cons (X 0) q))) volume):
    cycleCoeff (cylinder S) (cylProjection π) (Fin.cons (X 0) p) (Fin.cons (X 0) q) f=
      ∫t:ℂ,cycleCoeff S π (fun j=>slicePoly t (p j)) (fun j=>slicePoly t (q j)) (f∘timePair t):=by
  unfold cycleCoeff;rw [integral_timePair _ i]
  simp_rw [trace_time]
end EAC.ResultI.Weighted15
end
