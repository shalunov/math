module
public import WeightedCylinderSlice15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
open StrictCone (axis)
variable {n e:ℕ}
theorem polyDet_constRow (p:Fin e→Normal14.BP n) (j:Fin e) (t:ℂ) (eq:p j=C t)
    (g:Vec e→Vec n) (u:Vec e) (ag:AnalyticAt ℂ g u):polyDet p g u=0:=by
  let M:Matrix (Fin e) (Fin e) ℂ:=fun i k=>fderiv ℂ (projected p g) u (axis i) k
  rw [polyDet,←hVolume_axis];change M.det=0
  apply Matrix.det_eq_zero_of_column_eq_zero j;intro i
  let pr:Vec e→L[ℂ]ℂ:=.proj j
  have h:(pr ∘ projected p g)=fun _=>t:=by funext x;change eval (g x) (p j)=t;rw [eq,eval_C]
  have der:=congrArg (fun f:Vec e→ℂ=>fderiv ℂ f u) h
  rw [fderiv_comp u pr.differentiableAt (projected_analytic p ag).differentiableAt,pr.fderiv,(hasFDerivAt_const t u (𝕜:=ℂ)).fderiv] at der
  exact congrArg (fun L:Vec e→L[ℂ]ℂ=>L (axis i)) der

theorem cycleCoeff_constRow (S:Set (Vec n)) (π:Vec n→Vec e) (p q:Fin e→Normal14.BP n) (ψ:Vec n→ℂ)
    (whereConst:(∃i t,p i=C t) ∨ ∃j s,q j=C s):cycleCoeff S π p q ψ=0:=by
  unfold cycleCoeff;apply integral_eq_zero_of_ae;apply ae_of_all;intro u
  by_cases ne:Nonempty (FiberFrame S π u)
  · let F:=Classical.choice ne;rw [frameTrace_eq _ (coeffForm_local _ _ _) F]
    apply Finset.sum_eq_zero;intro j _
    rcases whereConst with ⟨i,t,eq⟩|⟨i,t,eq⟩
    · simp [coeffForm,polyDet_constRow p i t eq _ _ (F.good.self_of_nhds.1 j)]
    · simp [coeffForm,polyDet_constRow q i t eq _ _ (F.good.self_of_nhds.1 j)]
  · simp [frameTrace,ne]

def twoRows (i k:Fin n):Fin 2→Normal14.BP n:=![X i,X k]
theorem timeBank_rotate (i k:Fin n) (j l:Fin n) (S:Set (Vec n)) (π:Vec n→Vec 3) (f:Vec n→ℂ) (t:Fin n):
    cycleCoeff S π (doubleBank i k (fun _:Fin 1=>X t)) (doubleBank j l (fun _:Fin 1=>X t)) f=
    cycleCoeff S π (Fin.cons (X t) (twoRows i k)) (Fin.cons (X t) (twoRows j l)) f:=by
  let σ:Equiv.Perm (Fin 3):=(Equiv.swap 1 2).trans (Equiv.swap 0 1)
  have bank (a b:Fin n):doubleBank a b (fun _:Fin 1=>X t)=(Fin.cons (X t) (twoRows a b):Fin 3→Normal14.BP n)∘σ:=by
    funext v;fin_cases v <;>rfl
  have sg:Equiv.Perm.sign σ=1:=by decide
  unfold cycleCoeff;apply integral_congr_ae;apply ae_of_all;intro u
  by_cases ne:Nonempty (FiberFrame S π u)
  · let F:=Classical.choice ne
    rw [frameTrace_eq _ (coeffForm_local _ _ _) F,frameTrace_eq _ (coeffForm_local _ _ _) F]
    apply Finset.sum_congr rfl;intro m _
    simp only [coeffForm,bank,polyDet_perm _ σ _ _ (F.good.self_of_nhds.1 m),sg,Units.val_one,Int.cast_one,one_mul]
  · simp [frameTrace,ne]

@[simp] theorem slice_X_zero (t:ℂ):slicePoly t (X (0:Fin (n+1)))=C t:=by simp [slicePoly,slicePoly.timePairPoly]
@[simp] theorem slice_X_succ (t:ℂ) (i:Fin n):slicePoly t (X i.succ)=X i:=by simp [slicePoly,slicePoly.timePairPoly]
end EAC.ResultI.Weighted15
end
