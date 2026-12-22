module
public import StrictPolyCircle16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Cauchy
open Kummer
variable {d:ℕ}
def vals (v:Grid d):Vec d:=fun i=>(v i).val
theorem vals_on (v:Grid d):vals v∈punctured d:=fun i=>circle_inside _
theorem cons_on {z:ℂ} {t:Vec d} (hz:z∈Branch.disk 1) (ht:t∈punctured d): Fin.cons z t∈punctured (d+1):=by
  intro i;exact Fin.cases hz ht i
theorem cons_left (t:Vec d) (z:ℂ):AnalyticAt ℂ (fun a:ℂ=>(Fin.cons a t:Vec (d+1))) z:=by
  apply analyticAt_pi_iff.mpr;intro i;refine Fin.cases ?_ (fun j=>?_) i
  · exact analyticAt_id
  exact analyticAt_const
theorem cons_right (t:ℂ) (z:Vec d):AnalyticAt ℂ (fun a:Vec d=>(Fin.cons t a:Vec (d+1))) z:=by
  apply analyticAt_pi_iff.mpr;intro i;refine Fin.cases ?_ (fun j=>?_) i
  · exact analyticAt_const
  exact analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec d→Vec d) z from analyticAt_id) j

def kerVal (x:Vec d) (v:Grid d):ℂ:=∏i,(v i).val/((v i).val-x i)
theorem cauchy_eval (f:Vec d→ℂ) (M:ℝ) (an:AnalyticOnNhd ℂ f (punctured d))
    (bd:∀z∈punctured d,‖f z‖≤M) {x:Vec d} (hx:x∈punctured d) (sm:∀i,‖x i‖<rad)
    (F:Functions d) (agree:∀t,F t=kerVal x t*f (vals t)):iterMean d F=f x := by
  induction d generalizing M with
  | zero=>
    have e:=agree (Fin.elim0:Grid 0)
    change F Fin.elim0=f x
    simpa only [kerVal,Finset.prod_empty,Finset.univ_eq_empty,one_mul,Subsingleton.elim (vals _) x] using e
  | succ d ih=>
    let g (z:ℂ):=f (Fin.cons z (Fin.tail x))
    have ht : Fin.tail x∈punctured d:=fun i=>hx i.succ
    have gx (z:ℂ) (hz:z∈Branch.disk 1):DifferentiableAt ℂ g z:=
      ((an _ (cons_on hz ht)).comp (f:=fun a:ℂ=>(Fin.cons a (Fin.tail x):Vec (d+1))) (cons_left _ _)).differentiableAt
    have near:=disk_formula gx (fun z hz=>bd _ (cons_on hz ht)) (hx 0).2 (sm 0)
    have ex:g (x 0)=f x:=congrArg f (Fin.cons_self_tail x)
    change mean (sliceMean (iterMean d) F)=_
    rw [←ex,←near]
    apply mean_eq;intro a
    let c:=a.val/(a.val-x 0)
    let h (z:Vec d):=c * f (Fin.cons a.val z)
    have ac:AnalyticOnNhd ℂ h (punctured d):=fun z hz=>analyticAt_const.mul
      ((an _ (cons_on (circle_inside a) hz)).comp (cons_right a.val z))
    have bc (z:Vec d) (hz:z∈punctured d):‖h z‖≤‖c‖*M:=by
      change ‖c * _‖≤_;rw [norm_mul];exact mul_le_mul_of_nonneg_left (bd _ (cons_on (circle_inside a) hz)) (norm_nonneg _)
    apply ih h (‖c‖*M) ac bc ht (fun i=>sm i.succ) (face F a)
    intro t
    change F (Fin.cons a t)=_
    rw [agree];simp only [kerVal,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    have e:vals (Fin.cons a t)=Fin.cons a.val (vals t):=by funext i;exact Fin.cases rfl (fun _=>rfl) i
    rw [e];unfold h c Fin.tail;ring

/-- Riemann extension for bounded holomorphic functions on the punctured
polydisc: joint analytic extension on a full complex neighbourhood of the
origin, with no multivariable removable-singularity axiom. -/
theorem bounded_extends (f:Vec d→ℂ) (M:ℝ) (an:AnalyticOnNhd ℂ f (punctured d))
    (bd:∀z∈punctured d,‖f z‖≤M) :
    ∃g:Vec d→ℂ, (∀x,(∀i,‖x i‖<rad)→AnalyticAt ℂ g x) ∧
      ∀x∈punctured d,(∀i,‖x i‖<rad)→g x=f x := by
  let b:Functions d:=⟨fun t=>f (vals t),by
    apply ContinuousOn.comp_continuous an.continuousOn (continuous_pi fun i=>continuous_subtype_val.comp (continuous_apply i))
    exact vals_on⟩
  let g (x:Vec d):=iterMean d (kernel x*b)
  refine ⟨g,fun x hx=>(iterMean d).analyticAt _ |>.comp (f:=fun x=>kernel x*b) ((kernel_an hx).mul analyticAt_const),?_⟩
  intro x hx h
  apply cauchy_eval f M an bd hx h _;intro t
  change kernel x t * f (vals t)=_
  rw [kernel_spec h];rfl

end EAC.ResultI.Toric16.Cauchy
end
