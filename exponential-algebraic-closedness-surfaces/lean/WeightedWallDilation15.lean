module
public import WeightedPrescribedCycle15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
open StrictCone (axis)
variable {n:ℕ}

/-- Coordinate dilation and its exact holomorphic Jacobian. -/
def coordDil (s:Fin n→ℂ):Vec n→L[ℂ]Vec n:=
  .pi fun i=>((s i) • ContinuousLinearMap.id ℂ ℂ).comp (.proj i)
theorem coordDil_apply (s:Fin n→ℂ) (x:Vec n) (i:Fin n):coordDil s x i=s i*x i:=rfl
theorem coordDil_det (s:Fin n→ℂ):(coordDil s).det=∏i,s i:=by
  rw [coordDil,ContinuousLinearMap.det_pi]
  apply Finset.prod_congr rfl;intro i _
  change LinearMap.det (s i • (LinearMap.id:ℂ→ₗ[ℂ]ℂ))=s i
  simp
def coordEquiv (s:Fin n→ℂ) (nz:∀i,s i≠0):Vec n≃L[ℂ]Vec n:=
  ContinuousLinearEquiv.equivOfInverse (coordDil s) (coordDil (fun i=>(s i)⁻¹))
    (by intro x;funext i;change (s i)⁻¹*(s i*x i)=x i;rw [←mul_assoc,inv_mul_cancel₀ (nz i),one_mul])
    (by intro x;funext i;change s i*((s i)⁻¹*x i)=x i;rw [←mul_assoc,mul_inv_cancel₀ (nz i),one_mul])
theorem coord_axis (s:Fin n→ℂ) (j:Fin n):coordDil s (axis j)=s j • axis j:=by
  ext i;by_cases h:i=j
  · subst i;rfl
  · simp [coordDil_apply,StrictCone.axis,Pi.single_apply,h,Ne.symm h]

namespace Fan
variable {I:Type*} [Fintype I] [Nonempty I]
theorem weight_scale (A:I→Vec n→L[ℂ]ℂ) (X:Vec n→Vec n) (a:ℝ) (ap:0<a)
    (h:∀i x,A i (X x)=(a:ℂ)*A i x) (ε:ℝ) (x:Vec n) (i j:I):
    pairWeight (imaginary A) (a*ε) (X x) i j=pairWeight (imaginary A) ε x i j/a:=by
  have term (k):terms (imaginary A) (a*ε) (X x) k=terms (imaginary A) ε x k:=by
    unfold terms;congr 1;change (A k (X x)).im/(a*ε)=(A k x).im/ε
    rw [h,Complex.mul_im];simp [div_eq_mul_inv,ap.ne',mul_left_comm,mul_assoc,mul_comm]
  have norm:partition (imaginary A) (a*ε) (X x)=partition (imaginary A) ε x:=Finset.sum_congr rfl fun i _=>term i
  simp only [pairWeight,weights,term,norm,div_eq_mul_inv,mul_inv_rev];ring

theorem wall_coeff_scale (A:I→Vec n→L[ℂ]ℂ) (s:Fin n→ℝ) (a:ℝ) (ap:0<a)
    (h:∀i x,A i (coordDil (fun k=>(s k:ℂ)) x)=(a:ℂ)*A i x) {ε:ℝ} (ep:0<ε) (x:Vec n) (i j:Fin n):
    (s i:ℂ)*(s j:ℂ)*leviCoeff i j (wall A (a*ε)) (coordDil (fun k=>(s k:ℂ)) x)=(a:ℂ)*leviCoeff i j (wall A ε) x:=by
  let X:=coordDil (fun k=>(s k:ℂ))
  have ze (b c:I) (k:Fin n):(s k:ℂ)*edge A b c (axis k)=(a:ℂ)*edge A b c (axis k):=by
    have hb:=h b (axis k);have hc:=h c (axis k)
    rw [coord_axis,map_smul] at hb hc
    change (s k:ℂ)*A b (axis k)=a*A b (axis k) at hb
    change (s k:ℂ)*A c (axis k)=a*A c (axis k) at hc
    unfold edge;linear_combination hb-hc
  have one (b c:I):(s i:ℂ)*(s j:ℂ)*(pairWeight (imaginary A) (a*ε) (X x) b c:ℂ)*edge A b c (axis i)*conj (edge A b c (axis j))=
      a*(pairWeight (imaginary A) ε x b c:ℂ)*edge A b c (axis i)*conj (edge A b c (axis j)):=by
    rw [weight_scale A X a ap h,Complex.ofReal_div]
    have hi:=ze b c i;have hj:=congrArg conj (ze b c j)
    simp only [map_mul,Complex.conj_ofReal] at hj
    have prod:((s i:ℂ)*edge A b c (axis i))*((s j:ℂ)*conj (edge A b c (axis j)))=(a*edge A b c (axis i))*(a*conj (edge A b c (axis j))):=congrArg₂ (·*·) hi hj
    field_simp [show (a:ℂ)≠0 by exact_mod_cast ap.ne'];linear_combination (pairWeight (imaginary A) ε x b c:ℂ)*prod
  have l:=wall_coeff A (mul_pos ap ep) (X x) i j
  have r:=wall_coeff A ep x i j
  have eq: (s i:ℂ)*(s j:ℂ)*(4*leviCoeff i j (wall A (a*ε)) (X x))=(a:ℂ)*(4*leviCoeff i j (wall A ε) x):=by
    rw [l,r];simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro b _;apply Finset.sum_congr rfl;intro c _;linear_combination one b c
  change _*_*leviCoeff i j _ (X x)=_;linear_combination eq/4
end Fan
end EAC.ResultI.Weighted15
end
