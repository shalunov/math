module
public import WeightedTrueTimeMeasure15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open StrictCone (axis)
variable {n:ℕ}

def triplePoly (p q r:Normal14.BP n):Fin 3→Normal14.BP n:=Fin.cons p (Fin.cons q (fun _:Fin 1=>r))

theorem triplePoly_flip (p q r:Normal14.BP n) (g:Vec 3→Vec n) (v:Vec 3) (ag:AnalyticAt ℂ g v):
    polyDet (triplePoly p q r) g v= -polyDet (triplePoly r q p) g v:=by
  let σ:Equiv.Perm (Fin 3):=Equiv.swap 0 2
  have e:triplePoly r q p ∘ σ=triplePoly p q r:=by funext i;fin_cases i <;>simp [σ,Equiv.swap_apply_def,triplePoly] <;>rfl
  rw [←e,polyDet_perm _ _ _ _ ag];simp [σ,Equiv.Perm.sign_swap (by decide : (0:Fin 3)≠2)]

theorem triplePoly_tail (p q:Normal14.BP n) (L:Vec n→L[ℂ]ℂ) (g:Vec 3→Vec n) (v:Vec 3) (ag:AnalyticAt ℂ g v):
    polyDet (triplePoly p q (linearPoly L)) g v=∑i,L (axis i)*polyDet (triplePoly p q (X i)) g v:=by
  rw [triplePoly_flip _ _ _ _ _ ag]
  change -(polyDet (Fin.cons (linearPoly L) _) g v)=_
  rw [polyDet_linear_head _ _ _ _ ag,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro i _
  rw [triplePoly_flip p q (X i) g v ag];dsimp only [triplePoly];ring

end EAC.ResultI.Weighted15.Fan
end
