module
public import OrdinaryReadField16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory MvPolynomial
open scoped Classical ContDiff
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Toric16.General16
variable {p a d e:ℕ} {W:Set (Point (a+1))} {L:Layout W d}
def fanField (D:Catalogue L)(l₀ l₁:Cut (a+1))(τ:(ℝ×ℝ)→ℝ)(κ:WeightCone (a+1)→ℝ)
    (U V:WeightCone (a+1))(R:Branch p (a+1))(k j:Fin p):Vec p→ℂ:=
    readField R (mollified D l₀ l₁ τ κ U V (column R k) (column R j))
/-- Genuine first-order Stokes on an actual singular threefold after real
displacement in any ambient direction. The closed test is the mollified
positive *ordinary* fan and not a wedge of two exact potentials. -/
theorem ordinary_graph_stokes (D:Catalogue L)(m:Model W e)(ih:Fin d)
    (simple:Set.InjOn (fun f:Cut d=>f.ker) D.walls)(l₀ l₁:Cut (a+1))(τ:(ℝ×ℝ)→ℝ)(sf:ContDiff ℝ 1 τ)
    (κ:WeightCone (a+1)→ℝ)(ks:HasCompactSupport κ)(cs:ContDiff ℝ ∞ κ)
    {S:Set (Vec p)}(pr:ClosedPrime S)(up:¬AtLeast S id 4){π:Vec p→Vec 3}(cl:CycleClosed S π)
    (U V:WeightCone (a+1))(R:Branch p (a+1))(q:Fin 3→Normal14.BP p)
    (f:Vec p→ℂ)(fs:Smooth f)(fc:HasCompactSupport f):
    (∑j,∑k,∑i,cycleCoeff S π (triBank i k j) q
    (fun y=>dz i f y*fanField D l₀ l₁ τ κ U V R k j y))=0:=by
  let F:=fun (k j:Fin p)=>mollified D l₀ l₁ τ κ U V (column R k) (column R j)
  have sm(k j):ContDiff ℝ ∞ (F k j):=mollified_smooth D m l₀ l₁ τ (sf.differentiable one_ne_zero) κ ks cs .. 
  apply closed_slot false pr up cl q (fanField D l₀ l₁ τ κ U V R) (fun k j=>read_smooth R (sm k j)) _ f fs fc
  intro i k j x
  change dz i (readField R (F k j)) x+dz k (readField R (F j i)) x+dz j (readField R (F i k)) x=0
  simp only [read_dz R ((sm _ _).differentiable (by simp)),←mul_add,←Complex.ofReal_add]
  have z:=mollified_cyclic D m ih simple l₀ l₁ τ sf κ ks (cs.of_le (by simp)) U V
    (column R i) (column R k) (column R j) (R (imRead p x))
  change _*((testDeriv (F k j) _ _+testDeriv (F j i) _ _+testDeriv (F i k) _ _:ℝ):ℂ)=0
  rw [show testDeriv (F k j) _ _+_+_=0 from z,Complex.ofReal_zero,mul_zero]
end EAC.ResultI.StrictCone.Newton16
end
