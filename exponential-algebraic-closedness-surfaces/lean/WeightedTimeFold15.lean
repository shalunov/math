module
public import WeightedRealTime15
public import WeightedCylinderGeometry15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n e:ℕ}
def timeFold (f:Vec (n+1)→ℂ) (x:Vec n):ℂ:=∫t:ℂ,f (timePair t x)

theorem timePair_arg (x:Vec n):Continuous fun t:ℂ=>timePair t x:=continuous_pi fun i=>Fin.cases continuous_id (fun _=>continuous_const) i

theorem timeFold_slice_int {f:Vec (n+1)→ℂ} (fc:Continuous f) (fk:HasCompactSupport f) (x:Vec n):
    Integrable (fun t:ℂ=>f (timePair t x)) volume:=by
  apply (fc.comp (timePair_arg x)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (fk.image (continuous_apply 0))
  exact fun t ht=>⟨timePair t x,subset_tsupport f ht,rfl⟩

theorem integral_time_rev (H:Vec (e+1)→ℂ) (hi:Integrable H volume):
    (∫v,H v)=∫v:Vec e,∫t:ℂ,H (timePair t v):=by
  let E:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (e+1)=>ℂ) 0
  have mp:=(volume_preserving_piFinSuccAbove (fun _:Fin (e+1)=>ℂ) 0).symm
  have eq (p:ℂ×Vec e):E.symm p=timePair p.1 p.2:=by simp [E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,timePair]
  have i:Integrable (fun p:ℂ×Vec e=>H (E.symm p)) (volume.prod volume):=mp.integrable_comp_of_integrable hi
  calc _=∫p:ℂ×Vec e,H (E.symm p):=(mp.integral_comp' H).symm
       _=∫v:Vec e,∫t:ℂ,H (E.symm (t,v)):=integral_prod_symm _ i
       _=_:=by simp only [eq]

theorem sliceDet_eq {P:Fin e→Normal14.BP (n+1)} {p:Fin e→Normal14.BP n}
    (shift:∀t:ℂ,∃d:Vec e,∀x j,eval (timePair t x) (P j)=eval x (p j)+d j)
    (t:ℂ) (g:Vec e→Vec n) (v:Vec e):
    polyDet (fun j=>slicePoly t (P j)) g v=polyDet p g v:=by
  obtain ⟨d,hd⟩:=shift t
  have he:projected (fun j=>slicePoly t (P j)) g=fun z=>projected p g z+d:=by
    funext z j;change eval (g z) (slicePoly t (P j))=_;rw [eval_slice,hd];rfl
  rw [polyDet,he,fderiv_add_const];rfl

/-- Integrate the imaginary-time strip BEFORE taking any smoothing limit or
summing the sheets of the actual projection. Translation of projected edge
rows adds constants only, so the surviving surface Jacobian is exact. -/
theorem cycleCoeff_fold {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id (e+1)) (π:Vec n→Vec e)
    (P:Fin e→Normal14.BP (n+1)) (p:Fin e→Normal14.BP n)
    (shift:∀t:ℂ,∃d:Vec e,∀x j,eval (timePair t x) (P j)=eval x (p j)+d j)
    (f:Vec (n+1)→ℂ) (fc:Continuous f) (fk:HasCompactSupport f):
    cycleCoeff (cylinder S) (cylProjection π) (Fin.cons (X 0) P) (Fin.cons (X 0) P) f=
      cycleCoeff S π p p (timeFold f):=by
  let bank:Fin (e+1)→Normal14.BP (n+1):=Fin.cons (X 0) P
  have ig:=coeffForm_integrable (cylinder S) (cylinder_prime pr) (cylinder_dim_upper up) (cylProjection π) bank bank f fc fk
  unfold cycleCoeff;rw [integral_time_rev _ ig];apply integral_congr_ae;apply ae_of_all;intro v
  change (∫t:ℂ,frameTrace (cylinder S) (cylProjection π) (coeffForm f (Fin.cons (X 0) P) (Fin.cons (X 0) P)) (timePair t v))=_
  simp_rw [trace_time]
  by_cases yes:Nonempty (FiberFrame S π v)
  · let F:=Classical.choice yes
    simp only [frameTrace,dif_pos yes,coeffForm,Function.comp_apply,sliceDet_eq shift]
    rw [integral_finsetSum _ (fun j _=>((timeFold_slice_int fc fk _).mul_const _).mul_const _)]
    apply Finset.sum_congr rfl;intro j _
    rw [integral_mul_const,integral_mul_const,timeFold]
  · simp [frameTrace,yes]
end EAC.ResultI.Weighted15
end
