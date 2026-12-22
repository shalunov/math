module
public import WeightedCylinderFrame15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
open StrictCone (axis)
variable {n e:ℕ}

def slicePoly (t:ℂ) (p:Normal14.BP (n+1)):Normal14.BP n:=
  aeval (R:=ℂ) (timePairPoly t) p
where timePairPoly (t:ℂ):Fin (n+1)→Normal14.BP n:=Fin.cons (C t) X

theorem eval_slice (t:ℂ) (p:Normal14.BP (n+1)) (z:Vec n):eval z (slicePoly t p)=eval (timePair t z) p:=by
  change aeval z (aeval (slicePoly.timePairPoly t) p)=aeval (timePair t z) p
  rw [comp_aeval_apply (slicePoly.timePairPoly t) (aeval z)]
  apply congrArg (fun v=>aeval (R:=ℂ) v p);funext i;refine Fin.cases ?_ (fun j=>?_) i
  · change aeval z (C t)=t;exact aeval_C z t
  · change aeval z (X j)=z j;exact aeval_X z j

def insertTail : Vec e→L[ℂ]Vec (e+1):=.pi (Fin.cons 0 (fun i=>.proj i))
theorem timePair_deriv (t:ℂ) (v:Vec e):HasFDerivAt (timePair t) insertTail v:=by
  apply hasFDerivAt_pi.mpr;intro i;refine Fin.cases ?_ (fun j=>?_) i
  · exact hasFDerivAt_const t v
  · exact (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin e=>ℂ) j).hasFDerivAt

theorem insertTail_axis (j:Fin e):insertTail (axis j)=axis j.succ:=by
  funext i;refine Fin.cases ?_ (fun k=>?_) i
  · simp [insertTail,axis,Pi.single_apply]
  · simp [insertTail,axis,Pi.single_apply]

/-- A time differential in the holomorphic determinant kills *all* time
derivatives of the other rows. The other rows may themselves depend on time. -/
theorem polyDet_time (p:Fin e→Normal14.BP (n+1)) (g:Vec e→Vec n) (t:ℂ) (v:Vec e) (ag:AnalyticAt ℂ g v):
    polyDet (Fin.cons (X 0) p) (liftedSheet g) (timePair t v)=polyDet (fun i=>slicePoly t (p i)) g v:=by
  let y:=timePair t v
  let b:=projected p (liftedSheet g)
  let h:=fun y:Vec (e+1)=>y 0
  have gl:AnalyticAt ℂ (liftedSheet g) y:=timePair_analytic (time_analytic _) (ag.comp (tail_analytic _))
  have db:AnalyticAt ℂ b y:=projected_analytic p gl
  have row:projected (Fin.cons (X 0) p) (liftedSheet g)=rowHead h b:=by
    funext z i;refine Fin.cases (by simp [projected,rowHead,eval_X,h,liftedSheet]) (fun _=>rfl) i
  have col (k:Fin (e+1)):fderiv ℂ h y (axis k)=if k=0 then 1 else 0:=by
    let h':Vec (e+1)→L[ℂ]ℂ:=.proj 0
    change fderiv ℂ (⇑h') y (axis k)=_;rw [h'.fderiv];by_cases hk:k=0 <;>simp [h',axis,Pi.single_apply,hk,eq_comm]
  have proj:b ∘ timePair t=projected (fun i=>slicePoly t (p i)) g:=by
    funext z i;exact (eval_slice t (p i) (g z)).symm
  have der:(fderiv ℂ b y).comp insertTail=fderiv ℂ (projected (fun i=>slicePoly t (p i)) g) v:=
    ((db.differentiableAt.hasFDerivAt.comp v (timePair_deriv t v)).fderiv.symm.trans (congrArg (fun f:Vec e→Vec e=>fderiv ℂ f v) proj))
  change (fderiv ℂ _ y).det=(fderiv ℂ _ v).det
  rw [←hVolume_axis,←hVolume_axis,row,rowHead_volume h b (time_analytic _).differentiableAt db.differentiableAt,Finset.sum_eq_single 0]
  · simp only [col,if_true,Fin.val_zero,pow_zero,one_mul]
    apply congrArg Matrix.det;ext i j
    change fderiv ℂ b y (axis ((0:Fin (e+1)).succAbove i)) j=_
    rw [Fin.zero_succAbove,←insertTail_axis]
    exact congrFun (congrArg (fun L:Vec e→L[ℂ]Vec e=>L (axis i)) der) j
  · intro k _ hk;simp [col,hk]
  · simp
end EAC.ResultI.Weighted15
end
