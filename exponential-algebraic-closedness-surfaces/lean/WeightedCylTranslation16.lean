module
public import WeightedShellMotions16
public import OrdinaryTimeTransport16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Shell16
open StrictCone.Newton16 (timeOffset time_add lift_add)
variable {e n:ℕ}
def pickPolys (τ:Fin (e+1)→Fin (n+1)):Fin (e+1)→Normal14.BP (n+1):=fun k=>X (τ k)
theorem coord_det_translate (τ:Fin (e+1)→Fin (n+1)) (g:Vec e→Vec n) (u:Vec (e+1))(c:ℝ):
    polyDet (pickPolys τ) (liftedSheet g) (u+timeOffset e c)=polyDet (pickPolys τ) (liftedSheet g) u:=by
  let P:=projected (pickPolys τ) (liftedSheet g)
  have eq:(fun y=>P (y+timeOffset e c))=fun y=>P y+(fun j=>timeOffset n c (τ j)):=by
    funext y j;change eval (liftedSheet g (y+timeOffset e c)) (X (τ j))=eval (liftedSheet g y) (X (τ j))+_
    simp [lift_add]
  change (fderiv ℂ P (u+timeOffset e c)).det=(fderiv ℂ P u).det
  rw [←fderiv_comp_add_right (𝕜:=ℂ) (f:=P) (timeOffset e c),eq,fderiv_add_const]

theorem pick_cycle_translate (S:Set (Vec n))(π:Vec n→Vec e)(p q:Fin (e+1)→Fin (n+1))(f:Vec (n+1)→ℂ)(c:ℝ):
    cycleCoeff (cylinder S) (cylProjection π) (pickPolys p) (pickPolys q) f=
    cycleCoeff (cylinder S) (cylProjection π) (pickPolys p) (pickPolys q) (f∘motionShift n c):=by
  let F:=fun h=>frameTrace (cylinder S) (cylProjection π) (coeffForm h (pickPolys p) (pickPolys q))
  have shift (t:ℂ)(u:Vec e):F f (timePair t u+timeOffset e c)=F (f∘motionShift n c) (timePair t u):=by
    rw [time_add];change F f (timePair (t+c) u)=_
    by_cases he:Nonempty (FiberFrame S π u)
    · let G:=Classical.choice he
      rw [show F f (timePair (t+c) u)=_ from frameTrace_eq _ (coeffForm_local _ _ _) (G.liftTime (t+c)),
        show F (f∘motionShift n c) (timePair t u)=_ from frameTrace_eq _ (coeffForm_local _ _ _) (G.liftTime t)]
      apply Finset.sum_congr rfl;intro j _
      have te:timePair (t+c) u=timePair t u+timeOffset e c:=(time_add (timePair t u) c).symm
      change coeffForm f _ _ (liftedSheet (G.g j)) (timePair (t+c) u)=coeffForm _ _ _ (liftedSheet (G.g j)) (timePair t u)
      simp only [coeffForm,te,coord_det_translate,lift_add,Function.comp_apply]
      rw [show motionShift n c (liftedSheet (G.g j) (timePair t u))=_+timeOffset n c from add_comm ..]
    · have no (v:ℂ):¬Nonempty (FiberFrame (cylinder S) (cylProjection π) (timePair v u)):=fun ⟨G⟩=>he ⟨G.sliceTime⟩
      simp [F,frameTrace,no]
  change (∫u,F f u)=∫u,F (f∘motionShift n c) u
  calc _=∫u,F f (u+timeOffset e c):=(integral_add_right_eq_self _ _).symm
       _=_:=integral_congr_ae (ae_of_all _ fun u=>by simpa only [timePair_tail] using shift (u 0) (tailVec u))

def tripleIndex (i j k:Fin (n+1)):Fin 3→Fin (n+1):=![i,j,k]
theorem pick_triple (i j k:Fin (n+1)):
    doubleBank i j (fun _:Fin 1=>X k)=pickPolys (tripleIndex i j k):=by funext o;fin_cases o <;>rfl
end EAC.ResultI.Weighted15.Shell16
end
