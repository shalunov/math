module
public import WeightedParameterContact16
public import WeightedFirstCurrentError16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
open StrictCone
variable {n:ℕ}{V:Set (Point n)}
def rotRows {I:Type*}(a:I→Row n)(i:I):Vec n→L[ℂ]ℂ:=Complex.I • rowFormC (a i)
@[simp] theorem rot_read {J:Type*}(a:J→Row n)(i:J)(x:Vec n):
    imaginary (rotRows a) i x=(lin (a i) x).re:=by simp [imaginary,rotRows]
def sheet (w:WeightedContact V)(x:Vec 2):Vec n:=w.s (0,x)
theorem sheet_analytic (w:WeightedContact V){x:Vec 2}(xm:x∈w.O):AnalyticAt ℂ (sheet w) x:=
  (w.hol x xm).comp (analyticAt_const.prod analyticAt_id)
theorem row_edge_at (w:WeightedContact V){x:Vec 2}(xm:x∈w.O){k:Fin 2}{J:Type*}(a:J→Row n)(i j:J)
    (read:∀z∈w.O,lin (a i-a j) (sheet w z)=z k)(v:Vec 2):
    edge (rotRows a) i j (fderiv ℂ (sheet w) x v)=I*v k:=by
  let p:=rowFormC (a i-a j)
  have eq:p ∘ sheet w =ᶠ[𝓝 x] fun z=>z k:=by filter_upwards [w.openO.mem_nhds xm] with z zm;simpa only [p,comp_apply,rowFormC_eq] using read z zm
  have der:fderiv ℂ (p ∘ sheet w) x=p.comp (fderiv ℂ (sheet w) x):=fderiv_comp x p.differentiableAt (sheet_analytic w xm).differentiableAt |>.trans (by rw [p.fderiv])
  have read':p (fderiv ℂ (sheet w) x v)=v k:=by
    have u:=eq.fderiv_eq (𝕜:=ℂ)
    rw [der,show fderiv ℂ (fun z:Vec 2=>z k) x=ContinuousLinearMap.proj k from (ContinuousLinearMap.proj k:Vec 2→L[ℂ]ℂ).fderiv] at u
    exact congrArg (fun L:Vec 2→L[ℂ]ℂ=>L v) u
  simp only [p,rowFormC_eq,row_sub] at read'
  simp only [edge,rotRows,ContinuousLinearMap.smul_apply,smul_eq_mul,rowFormC_eq,←mul_sub,read']
theorem physical_minor (w:WeightedContact V){x:Vec 2}(xm:x∈w.O):
    edgeMinor (rotRows w.P.row) (rotRows w.Q.row) w.i w.j w.l w.r
       (fderiv ℂ (sheet w) x (axis 0)) (fderiv ℂ (sheet w) x (axis 1))= -1:=by
  have readP(z)(zm:z∈w.O):lin (w.P.row w.i-w.P.row w.j) (sheet w z)=z 0:=((w.inverse z zm).self_of_nhds).1
  have readQ(z)(zm:z∈w.O):lin (w.Q.row w.l-w.Q.row w.r) (sheet w z)=z 1:=((w.inverse z zm).self_of_nhds).2
  rw [edgeMinor,row_edge_at w xm _ _ _ readP,row_edge_at w xm _ _ _ readP,row_edge_at w xm _ _ _ readQ,row_edge_at w xm _ _ _ readQ]
  simp [axis,Pi.single_apply]
end EAC.ResultI.Weighted15.Fan
end
