module
public import WeightedCylinderSlice15
public import WeightedCylinderGeometry15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
open StrictCone (axis)
variable {n e:ℕ}

theorem slice_integrable (S:Set (Vec n)) (π:Vec n→Vec e) (p q:Fin e→Normal14.BP (n+1)) (f:Vec (n+1)→ℂ)
    (pr:ClosedPrime S) (up:¬AtLeast S id (e+1)) (fc:Continuous f) (hs:HasCompactSupport f):
    Integrable (fun t:ℂ=>cycleCoeff S π (fun j=>slicePoly t (p j)) (fun j=>slicePoly t (q j)) (f∘timePair t)) volume:=by
  let H:=frameTrace (cylinder S) (cylProjection π) (coeffForm f (Fin.cons (X 0) p) (Fin.cons (X 0) q))
  have h:Integrable H volume:=coeffForm_integrable _ (cylinder_prime pr) (cylinder_dim_upper up) _ _ _ _ fc hs
  let E:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (e+1)=>ℂ) 0
  have mp:=(volume_preserving_piFinSuccAbove (fun _:Fin (e+1)=>ℂ) 0).symm
  have i:Integrable (fun p:ℂ×Vec e=>H (E.symm p)) (volume.prod volume):=mp.integrable_comp_of_integrable h
  have eq (t:ℂ) (v:Vec e):E.symm (t,v)=timePair t v:=by simp [E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,timePair]
  have z:=i.integral_prod_left
  simpa only [eq,H,trace_time,cycleCoeff] using z

theorem time_wop (s:ℂ) (j:Fin n) (t:ℂ) {f:Vec (n+1)→ℂ} (sm:Smooth f):
    wop s (axis j) (f∘timePair t)=(wop s (axis j.succ) f)∘timePair t:=by
  funext x;have d:HasFDerivAt (f∘timePair t) ((fderiv ℝ f (timePair t x)).comp (insertTail.restrictScalars ℝ)) x:=
    ((sm.differentiable (by simp) _).hasFDerivAt).comp x ((timePair_deriv t x).restrictScalars ℝ)
  simp only [wop,dir,Function.comp_apply,d.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',map_smul,insertTail_axis]

theorem slice_coeff (f:Vec (n+1)→ℂ) (sm:Smooth f) (i j:Fin n) (t:ℂ):
    leviCoeff i j (f∘timePair t)=(leviCoeff i.succ j.succ f)∘timePair t:=by
  have st:ContDiff ℝ ∞ (timePair (n:=n) t):=by
    apply contDiff_pi.mpr;intro i;refine Fin.cases contDiff_const (fun j=>?_) i
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin n=>ℂ) j).contDiff
  have sf:Smooth (f∘timePair t):=sm.comp st
  rw [leviCoeff,db_wop _ sf,time_wop _ _ _ sm,←db_wop _ sm,dz_wop,time_wop _ _ _ (db_smooth _ sm),←dz_wop];rfl
end EAC.ResultI.Weighted15
end
