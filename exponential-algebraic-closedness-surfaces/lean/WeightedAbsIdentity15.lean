module
public import WeightedAbsLevi15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
def hessTest (S:Set (Vec n)) (π:Vec n→Vec 3) (g f H G:Vec n→ℂ):ℂ:=
  ∑j,∑i,leviAction S π (fun _:Fin 1=>X i) (fun _:Fin 1=>X j) (fun y=>g y*leviCoeff i j f y) H G

theorem abs_smooth_identity {V:Set (Vec (n+1))} (pr:ClosedPrime V) (up:¬AtLeast V id 4)
    {π:Vec (n+1)→Vec 3} (cl:CycleClosed V π) (f H G:Vec (n+1)→ℂ) (fs:Smooth f) (hs:Smooth H) (gs:Smooth G) (fc:HasCompactSupport f) {q:ℝ} (qp:0<q):
    hessTest V π (absWall q) f H G=(1/2:ℂ)*leviAction V π (fun _:Fin 1=>X 0) (fun _:Fin 1=>X 0)
      (fun y=>(thinKernel absKernel q (timeIm y):ℂ)*f y) H G:=by
  unfold hessTest;rw [←triAction_coeff,←triple_parts pr up cl f (absWall q) H G fs (absWall_smooth q) hs gs fc,triAction_coeff]
  let P:=fun i:Fin (n+1)=>fun _:Fin 1=>(X i:Normal14.BP (n+1))
  let M:=leviAction V π (P 0) (P 0) (fun y=>(thinKernel absKernel q (timeIm y):ℂ)*f y) H G
  have eq (j i):leviAction V π (P i) (P j) (fun y=>f y*leviCoeff i j (absWall q) y) H G= if j=0 then (if i=0 then (1/2:ℂ)*M else 0) else 0:=by
    by_cases zj:j=0
    · subst j
      by_cases zi:i=0
      · subst i;simp only [ite_true]
        rw [show (1/2:ℂ)*M=leviAction V π (P 0) (P 0) (fun x=>(1/2:ℂ)*((thinKernel absKernel q (timeIm x):ℂ)*f x)) H G from (leviAction_const_test ..).symm]
        apply congrArg (fun g=>leviAction V π _ _ g H G);funext y;rw [absWall_coeff qp];simp;ring
      · simp [absWall_coeff qp,zi,leviAction,cycleCoeff_zero]
    · simp [absWall_coeff qp,zj,leviAction,cycleCoeff_zero]
  change (∑j,∑i,leviAction V π (P i) (P j) _ H G)=(1/2:ℂ)*M
  simp only [eq];simp [Finset.sum_ite_irrel]
end EAC.ResultI.Weighted15
end
