module
public import WeightedTimeTerm15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open StrictCone (axis)
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def tValue (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) (B:J→Vec n→L[ℂ]ℂ) (b:J→ℝ) (ε δ:ℝ)
    (x u v:Vec n) (t:ℂ):ℝ:=
  (mixedLevi (potential (imaginary (displace A a)) ε) (potential (imaginary (displace B b)) δ)
    (timePair t x) (timePair 0 u) (timePair 0 v)).re

theorem folded_jet (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a:I→ℝ) (b:J→ℝ)
    {ε δ:ℝ} (ep:0<ε) (dp:0<δ) (f:Vec (n+1)→ℂ) (g:Vec 2→Vec n) (v:Vec 2)
    (ag:AnalyticAt ℂ g v) (t:ℂ):
    let P:=displace A a;let Q:=displace B b;let x:=g v
    let u:=fderiv ℂ g v (axis 0);let w:=fderiv ℂ g v (axis 1)
    (16:ℂ)*(∑c,∑d,∑i,∑j,coeffForm (fun z=>f (timePair t z)*mixedWeight P Q ε δ (timePair t z) i j c d)
       (edgePolys A B i j c d) (edgePolys A B i j c d) g v)=f (timePair t x)*(tValue A a B b ε δ x u w t:ℂ):=by
  intro P Q x u w
  have edgeFix (i j:I) (k l:J):
    edgeMinor P Q i j k l (timePair 0 u) (timePair 0 w)=edgeMinor A B i j k l u w:=by simp [edgeMinor,edge,P,Q,displace_apply]
  rw [tValue,mixed_positive_sum _ _ ep dp,Complex.ofReal_re]
  simp only [Finset.mul_sum,Complex.ofReal_sum,coeffForm,mixedWeight,polyDet,minor_jac _ _ _ _ _ _ _ _ ag.differentiableAt]
  rw [swap_blocks]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro l _
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,←Complex.mul_conj',show displace A a=P from rfl,show displace B b=Q from rfl,edgeFix,x,u,w];ring

/-- Take the one complex-time integral sheetwise on the original projection;
the projected area normals remain the actual old surface normals. -/
theorem folded_density (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a:I→ℝ) (b:J→ℝ)
    {ε δ:ℝ} (ep:0<ε) (dp:0<δ) (f:Vec (n+1)→ℂ) (fc:Continuous f) (fk:HasCompactSupport f)
    (g:Vec 2→Vec n) (v:Vec 2) (ag:AnalyticAt ℂ g v):
    let P:=displace A a;let Q:=displace B b
    (16:ℂ)*(∑c,∑d,∑i,∑j,coeffForm (timeFold (fun y=>f y*mixedWeight P Q ε δ y i j c d))
       (edgePolys A B i j c d) (edgePolys A B i j c d) g v)=
      ∫t:ℂ,f (timePair t (g v))*(tValue A a B b ε δ (g v) (fderiv ℂ g v (axis 0)) (fderiv ℂ g v (axis 1)) t:ℂ):=by
  intro P Q
  let E:=fun (s:J×J×I×I)=>edgePolys A B s.2.2.1 s.2.2.2 s.1 s.2.1
  let F:=fun (s:J×J×I×I) y=>f y*mixedWeight P Q ε δ y s.2.2.1 s.2.2.2 s.1 s.2.1
  let T:=fun (s:J×J×I×I) t=>coeffForm ((F s)∘timePair t) (E s) (E s) g v
  have ci (s:J×J×I×I):Continuous (F s):=fc.mul (((pairWeight_smooth P ε _ _).continuous.mul (pairWeight_smooth Q δ _ _).continuous).div_const _)
  have kg (s:J×J×I×I):HasCompactSupport (F s):=fk.mul_right
  have it (s:J×J×I×I):Integrable (T s) volume:=((timeFold_slice_int (ci s) (kg s) _).mul_const _).mul_const _
  have eq (s:J×J×I×I):coeffForm (timeFold (F s)) (E s) (E s) g v=∫t,T s t:=by simp only [T,coeffForm,timeFold,Function.comp_apply,integral_mul_const]
  calc
    _=16*∑s:J×J×I×I,coeffForm (timeFold (F s)) (E s) (E s) g v:=by simp only [Fintype.sum_prod_type,F,E]
    _=16*∫t,∑s:J×J×I×I,T s t:=by simp_rw [eq];rw [integral_finsetSum _ (fun s _=>it s)]
    _=_:=by
      rw [←integral_const_mul];apply integral_congr_ae;apply ae_of_all;intro t
      simpa only [Fintype.sum_prod_type,T,E,F,Function.comp_def] using folded_jet A B a b ep dp f g v ag t
end EAC.ResultI.Weighted15.Fan
end
