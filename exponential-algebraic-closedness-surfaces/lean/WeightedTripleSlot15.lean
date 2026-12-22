module
public import WeightedCompactTest15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
def triBank (i k a:Fin n):Fin 3→Normal14.BP n:=doubleBank i k (fun _:Fin 1=>X a)
theorem triDet_flip (a k i:Fin n) (g:Vec 3→Vec n) (v:Vec 3) (ag:AnalyticAt ℂ g v):
    polyDet (triBank a k i) g v= -polyDet (triBank i k a) g v:=by
  let σ:Equiv.Perm (Fin 3):=Equiv.swap 0 2
  have e:triBank i k a ∘ σ=triBank a k i:=by funext j;fin_cases j <;>simp [σ,Equiv.swap_apply_def,triBank,doubleBank] <;>rfl
  rw [←e,polyDet_perm _ _ _ _ ag];simp [σ,Equiv.Perm.sign_swap (by decide : (0:Fin 3)≠2)]
theorem triCoeff_flip (S:Set (Vec n)) (π:Vec n→Vec 3) (p:Fin 3→Normal14.BP n) (i k a:Fin n) (f:Vec n→ℂ):
    cycleCoeff S π (triBank a k i) p f= -cycleCoeff S π (triBank i k a) p f:=by
  unfold cycleCoeff;rw [←integral_neg];apply integral_congr_ae;apply ae_of_all;intro v
  by_cases h:Nonempty (FiberFrame S π v)
  · simp only [frameTrace,dif_pos h,←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro j _
    rw [coeffForm,coeffForm,triDet_flip _ _ _ _ _ ((Classical.choice h).good.self_of_nhds.1 j)];ring
  · simp [frameTrace,h]
theorem triSlot_flip (t:Bool) (S:Set (Vec n)) (π:Vec n→Vec 3) (p:Fin 3→Normal14.BP n) (i k a:Fin n) (f:Vec n→ℂ):
    cycleSlot t S π (fun _:Fin 1=>X i) p a k f= -cycleSlot t S π (fun _:Fin 1=>X a) p i k f:=by
  cases t
  · exact triCoeff_flip .. 
  · have h:=triCoeff_flip S π p i k a (fun x=>conj (f x));apply_fun conj at h
    change cycleCoeff S π p (triBank a k i) f = -cycleCoeff S π p (triBank i k a) f
    simpa only [map_neg,cycleCoeff_conj,Complex.conj_conj] using h
end EAC.ResultI.Weighted15
end
