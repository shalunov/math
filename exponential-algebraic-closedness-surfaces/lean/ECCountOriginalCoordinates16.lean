module
public import ECCountOriginalSliceChart16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.OrdLift16 StrictCone.Freeze15 StrictCone.Freeze15.Rows Return14
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}{L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}
variable (F:ResidualFrame L B)
def hVal (x:Vec n):Vec B.h:=expo (addMap B.L x)
def scaledBack (c:Vec (n-B.h))(x:Vec n)(y:Vec (n-B.h)):Point n:=
    (x,monMap B.baseLift (hVal (B:=B) x)*monMap F.R (c⁻¹*y))
def observed (c:Vec (n-B.h))(p:Point n):Vec (n-B.h):=c*monMap F.S p.2
def rawSlot (c:Vec (n-B.h))(x:Vec n)(y:Vec (n-B.h)):Vec ((n+B.h)+(n-B.h)):=
    Fin.append (Fin.append x (hVal (B:=B) x)) (c⁻¹*y)
theorem raw_values (c:Vec (n-B.h))(x:Vec n)(y:Vec (n-B.h)):
    let u:=rawSlot (B:=B) c x y
    resAdd (n:=n) (h:=B.h) (k:=n-B.h) u=x ∧ resH (n:=n) (h:=B.h) (k:=n-B.h) u=hVal (B:=B) x ∧
      resS (n:=n) (h:=B.h) (k:=n-B.h) u=c⁻¹*y:=by
  refine ⟨funext fun i=>?_,funext fun i=>?_,funext fun i=>?_⟩ <;> simp [resAdd,resH,resS,rawSlot]
theorem scaled_true (cv:ClosedG V)(c:Vec (n-B.h))(ct:Torus c)(x:Vec n)(y:Vec (n-B.h))(yt:Torus y)
    (mem:rawSlot (B:=B) c x y∈residualTotal V B.L F.S):
    let p:=scaledBack F c x y
    p∈V ∧monMap B.L p.2=hVal (B:=B) x ∧observed F c p=y:=by
  have e:=raw_values (B:=B) c x y
  have ht:Torus (hVal (B:=B) x):=fun j=>Complex.exp_ne_zero _
  have st:Torus (c⁻¹*y):=fun j=>mul_ne_zero (inv_ne_zero (ct j)) (yt j)
  have v:=closed_residual_lift V cv _ _ _ _ F.blocks.2.1 mem (e.2.1 ▸ ht) (e.2.2 ▸ st)
  have back:resBack B.baseLift F.R (rawSlot (B:=B) c x y)=scaledBack F c x y:=by simp only [resBack,scaledBack,e.1,e.2.1,e.2.2]
  have both:=recover_both F ht st
  refine ⟨back ▸ v,both.1,?_⟩
  change c*(monMap F.S (monMap B.baseLift _*monMap F.R _))=y;rw [both.2]
  ext j;change c j*((c j)⁻¹*y j)=y j;field_simp [ct j]
theorem point_to_param (cv:ClosedG V)(c:Vec (n-B.h))(ct:Torus c){p:Point n}(pv:p∈V)
    (h:monMap B.L p.2=hVal (B:=B) p.1):
    rawSlot (B:=B) c p.1 (observed F c p)=residualSlot B.L F.S p ∧scaledBack F c p.1 (observed F c p)=p:=by
  have cancel:c⁻¹*observed F c p=monMap F.S p.2:=by
    funext j;change (c j)⁻¹*(c j*monMap F.S p.2 j)=_;field_simp [ct j]
  constructor
  · simp only [rawSlot,residualSlot,mixedSlot,←h,cancel]
  · refine Prod.ext ?_ ?_
    · rfl
    · change monMap B.baseLift _*monMap F.R _=_
      rw [←h,cancel,←mon_comp _ _ (cv.1 p pv),←mon_comp _ _ (cv.1 p pv),←mon_plus _ _ (cv.1 p pv),F.blocks.2.1,mon_one]
theorem torus_observed_cont (c:Vec (n-B.h)){p:Point n}(tp:Torus p.2):ContinuousAt (observed F c) p:=
    continuousAt_const.mul ((continuousAt_pi.mpr (fun j=>(analytic_monMap_at _ j _ tp).continuousAt)).comp continuous_snd.continuousAt)
theorem hVal_analytic (x:Vec n):AnalyticAt ℂ (hVal (B:=B)) x:=
    by
  have el:addMap B.L=(integralRows B.L).toContinuousLinearMap:=funext (fun z=>(integralRows_apply B.L z).symm)
  unfold hVal;rw [el];exact (expo_analytic _).comp ((integralRows B.L).toContinuousLinearMap.analyticAt x)
set_option backward.isDefEq.respectTransparency false in
theorem scaledBack_cont (c:Vec (n-B.h))(ct:Torus c)(x:Vec n)(y:Vec (n-B.h))(ty:Torus y):
    ContinuousAt (fun v:Vec n×Vec (n-B.h)=>scaledBack F c v.1 v.2) (x,y):=by
  have ht:Torus (hVal (B:=B) x):=fun j=>Complex.exp_ne_zero _
  have st:Torus (c⁻¹*y):=fun j=>mul_ne_zero (inv_ne_zero (ct j)) (ty j)
  have ha:ContinuousAt (fun v:Vec n×Vec (n-B.h)=>hVal (B:=B) v.1) (x,y):=ContinuousAt.comp (f:=Prod.fst) (g:=hVal (B:=B)) (hVal_analytic (B:=B) x).continuousAt continuous_fst.continuousAt
  have sa:ContinuousAt (fun v:Vec n×Vec (n-B.h)=>c⁻¹*v.2) (x,y):=continuousAt_const.mul continuous_snd.continuousAt
  have a:ContinuousAt (monMap B.baseLift) (hVal (B:=B) x):=continuousAt_pi.mpr (fun j=>(analytic_monMap_at _ j _ ht).continuousAt)
  have b:ContinuousAt (monMap F.R) (c⁻¹*y):=continuousAt_pi.mpr (fun j=>(analytic_monMap_at _ j _ st).continuousAt)
  exact continuous_fst.continuousAt.prodMk ((a.comp (f:=fun v:Vec n×Vec (n-B.h)=>hVal (B:=B) v.1) ha).mul (ContinuousAt.comp (g:=monMap F.R) (f:=fun v:Vec n×Vec (n-B.h)=>c⁻¹*v.2) b sa))
theorem raw_continuous (c:Vec (n-B.h)):Continuous (fun v:Vec n×Vec (n-B.h)=>rawSlot (B:=B) c v.1 v.2):=by
  apply continuous_pi;intro i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · refine Fin.addCases (fun k=>?_) (fun k=>?_) j
    · simp only [rawSlot,Fin.append_left];exact (continuous_apply _).comp continuous_fst
    · simp only [rawSlot,Fin.append_left,Fin.append_right]
      exact (continuous_apply _).comp ((continuous_iff_continuousAt.mpr (fun x=>(hVal_analytic (B:=B) x).continuousAt)).comp continuous_fst)
  · simp only [rawSlot,Fin.append_right,Pi.mul_apply]
    exact continuous_const.mul ((continuous_apply _).comp continuous_snd)
end EAC.ResultI.Phase15
end



