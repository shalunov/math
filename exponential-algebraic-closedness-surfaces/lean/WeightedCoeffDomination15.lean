module
public import WeightedCompactTest15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n e:ℕ}

theorem coeffForm_diag (p:Fin e→Normal14.BP n) (h:Vec n→ℝ) (g:Vec e→Vec n) (v:Vec e):
    coeffForm (fun x=>(h x:ℂ)) p p g v=(h (g v)*‖polyDet p g v‖^2:ℝ):=by
  simp only [coeffForm,mul_assoc,Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow]

theorem coeffForm_cmp (p q:Fin e→Normal14.BP n) (f:Vec n→ℂ) (h:Vec n→ℝ) (ub:∀x,‖f x‖≤h x) (g:Vec e→Vec n) (v:Vec e):
    ‖coeffForm f p q g v‖≤(coeffForm (fun x=>(h x:ℂ)) p p g v).re+(coeffForm (fun x=>(h x:ℂ)) q q g v).re:=by
  rw [coeffForm_diag,coeffForm_diag];simp only [coeffForm,norm_mul,Complex.norm_conj,Complex.ofReal_re]
  have hn:0≤h (g v):=(norm_nonneg _).trans (ub _)
  calc _≤h (g v)*(‖polyDet p g v‖*‖polyDet q g v‖):=by rw [←mul_assoc];gcongr;exact ub _
       _≤h (g v)*(‖polyDet p g v‖^2+‖polyDet q g v‖^2):=by
         gcongr; nlinarith [sq_nonneg (‖polyDet p g v‖-‖polyDet q g v‖),sq_nonneg ‖polyDet p g v‖,sq_nonneg ‖polyDet q g v‖]
       _=_:=mul_add .. 

theorem cycleCoeff_cmp {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id (e+1)) (π:Vec n→Vec e)
    (p q:Fin e→Normal14.BP n) (f:Vec n→ℂ) (h:Vec n→ℝ) (fc:Continuous f) (fh:HasCompactSupport f)
    (hc:Continuous h) (hh:HasCompactSupport h) (ub:∀x,‖f x‖≤h x):
    ‖cycleCoeff S π p q f‖≤(cycleCoeff S π p p (fun x=>(h x:ℂ))).re+(cycleCoeff S π q q (fun x=>(h x:ℂ))).re:=by
  let F:=frameTrace S π (coeffForm f p q)
  let D:=fun b:Fin e→Normal14.BP n=>frameTrace S π (coeffForm (fun x=>(h x:ℂ)) b b)
  have di (b):Integrable (D b) volume:=coeffForm_integrable S pr up π _ _ _ (Complex.continuous_ofReal.comp hc) (hh.comp_left (by simp : (0:ℝ)=(0:ℂ)))
  have fi:Integrable F volume:=coeffForm_integrable S pr up π p q f fc fh
  have bd (v):‖F v‖≤(D p v).re+(D q v).re:=by
    by_cases yes:Nonempty (FiberFrame S π v)
    · simp only [F,D,frameTrace,dif_pos yes,Complex.re_sum,←Finset.sum_add_distrib]
      exact (norm_sum_le ..).trans (Finset.sum_le_sum (fun j _=>coeffForm_cmp p q f h ub _ v))
    · simp [F,D,frameTrace,yes]
  change ‖∫u,F u‖≤(∫u,D p u).re+(∫u,D q u).re
  have ri (b):Integrable (fun u=>(D b u).re) volume:=(di b).re
  calc _≤∫u,‖F u‖:=norm_integral_le_integral_norm _
       _≤∫u,(D p u).re+(D q u).re:=integral_mono fi.norm ((ri p).add (ri q)) bd
       _=_:=by rw [integral_add (ri p) (ri q)];exact congrArg₂ (·+·) (integral_re (di p)) (integral_re (di q))
end EAC.ResultI.Weighted15
end
