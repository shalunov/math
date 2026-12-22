module
public import WeightedCycleClosed15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial Matrix Module
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
open StrictCone (axis)
variable {n e r:ℕ}

theorem polyDet_perm (p:Fin e→MvPolynomial (Fin n) ℂ) (σ:Equiv.Perm (Fin e))
    (g:Vec e→Vec n) (u:Vec e) (ag:AnalyticAt ℂ g u):
    polyDet (p ∘ σ) g u=(Equiv.Perm.sign σ:ℤ)*polyDet p g u:=by
  let L:(Fin e→MvPolynomial (Fin n) ℂ)→Matrix (Fin e) (Fin e) ℂ:=fun b i j=>fderiv ℂ (projected b g) u (axis i) j
  have vol (b:Fin e→MvPolynomial (Fin n) ℂ):polyDet b g u=Matrix.det (L b):=(hVolume_axis (projected b g) u).symm
  have entry (b:Fin e→MvPolynomial (Fin n) ℂ) i j:
    L b i j=fderiv ℂ (fun y=>eval (g y) (b j)) u (axis i):=by
    have df:=((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin e=>ℂ) j).hasFDerivAt.comp u (projected_analytic b ag).differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (fun L:Vec e→L[ℂ]ℂ=>L (axis i)) df).symm
  have mx:L (p ∘ σ)=Matrix.submatrix (L p) id σ:=by
    ext i j;change L _ i j=L p i (σ j);rw [entry,entry];rfl
  rw [vol,vol,mx];exact Matrix.det_permute' σ (L p)

abbrev doubleBank (i k:Fin n) (p:Fin r→MvPolynomial (Fin n) ℂ):Fin ((r+1)+1)→MvPolynomial (Fin n) ℂ:=Fin.cons (X i) (Fin.cons (X k) p)

theorem polyDet_flip (i k:Fin n) (p:Fin r→MvPolynomial (Fin n) ℂ) (g:Vec ((r+1)+1)→Vec n) (u:Vec ((r+1)+1)) (ag:AnalyticAt ℂ g u):
    polyDet (doubleBank k i p) g u= -polyDet (doubleBank i k p) g u:=by
  let σ:Equiv.Perm (Fin ((r+1)+1)):=Equiv.swap 0 1
  have flip:doubleBank i k p ∘ σ=doubleBank k i p:=Matrix.cons_cons_comp_swap_zero_one _ _ _
  rw [←flip,polyDet_perm _ _ _ _ ag]
  have h:(0:Fin ((r+1)+1))≠1:=by exact Fin.zero_ne_one
  simp [σ,Equiv.Perm.sign_swap h]

theorem cycleCoeff_flip (S:Set (Vec n)) (π:Vec n→Vec ((r+1)+1)) (i k:Fin n) (p:Fin r→MvPolynomial (Fin n) ℂ)
    (q:Fin ((r+1)+1)→MvPolynomial (Fin n) ℂ) (f:Vec n→ℂ):cycleCoeff S π (doubleBank k i p) q f= -cycleCoeff S π (doubleBank i k p) q f:=by
  unfold cycleCoeff;rw [←integral_neg];apply integral_congr_ae;apply ae_of_all;intro u
  by_cases h:Nonempty (FiberFrame S π u)
  · simp only [frameTrace,dif_pos h,←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro j _
    rw [coeffForm,coeffForm,polyDet_flip _ _ _ _ _ ((Classical.choice h).good.self_of_nhds.1 j)];ring
  · simp [frameTrace,h]

theorem cycleCoeff_flip_bar (S:Set (Vec n)) (π:Vec n→Vec ((r+1)+1)) (i k:Fin n) (p:Fin r→MvPolynomial (Fin n) ℂ)
    (q:Fin ((r+1)+1)→MvPolynomial (Fin n) ℂ) (f:Vec n→ℂ):cycleCoeff S π q (doubleBank k i p) f= -cycleCoeff S π q (doubleBank i k p) f:=by
  have h:=cycleCoeff_flip S π i k p q (fun y=>conj (f y))
  apply_fun conj at h;simpa only [map_neg,cycleCoeff_conj,Complex.conj_conj] using h

theorem cycleCoeff_add (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (e+1)) (π:Vec n→Vec e)
    (p q:Fin e→MvPolynomial (Fin n) ℂ) (f h:Vec n→ℂ) (fc:Continuous f) (hc:Continuous h) (fs:HasCompactSupport f) (hs:HasCompactSupport h):
    cycleCoeff S π p q (fun y=>f y+h y)=cycleCoeff S π p q f+cycleCoeff S π p q h:=by
  unfold cycleCoeff;rw [←integral_add (coeffForm_integrable S pr up π _ _ _ fc fs) (coeffForm_integrable S pr up π _ _ _ hc hs)]
  apply integral_congr_ae;apply ae_of_all;intro u;by_cases t:Nonempty (FiberFrame S π u)
  · simp only [frameTrace,dif_pos t,coeffForm,add_mul,Finset.sum_add_distrib]
  · simp [frameTrace,t]
end EAC.ResultI.Weighted15
end
