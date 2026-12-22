module
public import WeightedExponentialMass15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial Matrix
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open StrictCone (axis)
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def linearPoly (L:Vec n→L[ℂ]ℂ):MvPolynomial (Fin n) ℂ:=∑j,C (L (axis j))*X j
@[simp] theorem linearPoly_eval (L:Vec n→L[ℂ]ℂ) (x:Vec n):eval x (linearPoly L)=L x:=by
  simp only [linearPoly,_root_.map_sum,map_mul,eval_C,eval_X]
  have h:x=∑j,x j • axis j:=by
    nth_rw 1 [← Finset.univ_sum_single x]
    apply Finset.sum_congr rfl;intro j _
    change Pi.single j (x j)= x j • Pi.single j 1
    rw [←Pi.single_smul,smul_eq_mul,mul_one]
  nth_rw 2 [h]
  rw [_root_.map_sum];apply Finset.sum_congr rfl;intro j _;rw [map_smul,smul_eq_mul,mul_comm]

def edgePolys (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J):Fin 2→MvPolynomial (Fin n) ℂ:=
  ![linearPoly (A i-A j),linearPoly (B k-B l)]

theorem edgePolys_zero (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J) {e:ℕ} (g:Vec e→Vec n) (v:Vec e):
    projected (edgePolys A B i j k l) g v 0=edge A i j (g v):=by simp [projected,edgePolys,edge]
theorem edgePolys_one (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J) {e:ℕ} (g:Vec e→Vec n) (v:Vec e):
    projected (edgePolys A B i j k l) g v 1=edge B k l (g v):=by simp [projected,edgePolys,edge]

theorem minor_jac (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J) (g:Vec 2→Vec n)
    (v:Vec 2) (dg:DifferentiableAt ℂ g v):
    (fderiv ℂ (projected (edgePolys A B i j k l) g) v).det=
      edgeMinor A B i j k l (fderiv ℂ g v (axis 0)) (fderiv ℂ g v (axis 1)):=by
  let T:Vec n→L[ℂ]Vec 2:=ContinuousLinearMap.pi ![A i-A j,B k-B l]
  let p:=edgePolys A B i j k l
  have eq:projected p g=T∘g:=by
    funext x u;fin_cases u
    · exact edgePolys_zero A B i j k l g x
    · exact edgePolys_one A B i j k l g x
  change (fderiv ℂ (projected p g) v).det=_
  rw [←hVolume_axis,eq]
  change Matrix.det (fun a b=>fderiv ℂ (T∘g) v (axis a) b)=_
  rw [(T.hasFDerivAt.comp v dg.hasFDerivAt).fderiv]
  let M:Matrix (Fin 2) (Fin 2) ℂ:=fun a b=>(T.comp (fderiv ℂ g v)) (axis a) b
  change M.det=_
  rw [Matrix.det_fin_two M]
  let u₀:=fderiv ℂ g v (axis 0)
  let u₁:=fderiv ℂ g v (axis 1)
  change (A i u₀-A j u₀)*(B k u₁-B l u₁)-(B k u₀-B l u₀)*(A i u₁-A j u₁)=
      (A i u₀-A j u₀)*(B k u₁-B l u₁)-(A i u₁-A j u₁)*(B k u₀-B l u₀)
  ring

theorem fan_pair_dominate (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J)
    {a b:ℝ} (ap:0<a) (bp:0<b) (g:Vec 2→Vec n) (v:Vec 2) (ag:AnalyticAt ℂ g v):
    ENNReal.ofReal (pairWeight (imaginary A) a (g v) i j*pairWeight (imaginary B) b (g v) k l*
      ‖edgeMinor A B i j k l (fderiv ℂ g v (axis 0)) (fderiv ℂ g v (axis 1))‖^2)≤
      bankJac (edgePolys A B i j k l) g v^2*ENNReal.ofReal (envelope Finset.univ ![a,b] (projected (edgePolys A B i j k l) g v)):=by
  let p:=edgePolys A B i j k l
  have e:envelope Finset.univ ![a,b] (projected p g v)=laplace a (edge A i j (g v)).im*laplace b (edge B k l (g v)).im:=by
    simp only [envelope,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,edgePolys_zero,edgePolys_one,p]
  rw [e]
  change _≤(ENNReal.ofReal ‖(fderiv ℂ (projected p g) v).det‖)^2*_
  rw [←ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.ofReal_mul (sq_nonneg _),minor_jac _ _ _ _ _ _ _ _ ag.differentiableAt]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (‖_‖^2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul (hessian_exp_strip _ ap ..) (hessian_exp_strip _ bp ..) (pairWeight_nonneg _ bp ..) (laplace_nonneg ap _)
end EAC.ResultI.Weighted15.Fan
end
