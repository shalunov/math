module
public import StrictAngularFlat16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace EAC.ResultI.Weighted15.Shell16
open StrictCone (axis)
variable {n:ℕ}
theorem grad_timeIm (k:Fin (n+1)):gradient timeIm 0 k=(if k=0 then -Complex.I/2 else 0):=by
  have a:timeIm (axis k)=0:=by
    change (axis k (0:Fin (n+1))).im=0;by_cases h:k=0 <;>simp [StrictCone.axis,Pi.single_apply,h,eq_comm]
  have b:timeIm (Complex.I • axis k)=(if k=0 then 1 else 0):=by
    change (Complex.I * axis k (0:Fin (n+1))).im=_;by_cases h:k=0 <;>simp [StrictCone.axis,Pi.single_apply,h,eq_comm]
  rw [grad_at (timeIm (n:=n)).hasFDerivAt,a,b];by_cases h:k=0 <;>simp [h]
theorem time_pair (M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)(x:Vec (n+1))(hx:timeIm x≠0):
    HermitianPair M (logLinear timeIm) (logLinear timeIm) x=(M 0 0 x).re/(4*|timeIm x|^2):=by
  let t:=timeIm x
  let q:ℂ:=(t:ℂ)⁻¹*(-Complex.I/2)
  have gr i:gradient (logLinear timeIm) x i=if i=0 then q else 0:=by
    rw [grad_log _ hx];change (t:ℂ)⁻¹*gradient timeIm 0 i=_;rw [grad_timeIm];by_cases h:i=0 <;>simp [h,q]
  have rr:rowForm (fun i j=>M i j x) (gradient (logLinear timeIm) x) (gradient (logLinear timeIm) x)=q*conj q*M 0 0 x:=by
    classical
    have co(i:Fin (n+1)):conj (if i=0 then q else 0)=(if i=0 then conj q else 0):=by by_cases h:i=0 <;> simp [h]
    simp [rowForm,gr,co,ite_mul,mul_ite]
  have qq:q*conj q=((1/(4*t^2):ℝ):ℂ):=by
    simp only [q,map_mul,map_inv₀,Complex.conj_ofReal,map_div₀,map_neg,Complex.conj_I,map_ofNat,neg_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow]
    have nz:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hx
    field_simp;ring_nf;simp [Complex.I_sq]
  rw [HermitianPair,rr,qq,Complex.re_ofReal_mul,sq_abs]
  dsimp only [t];ring
end EAC.ResultI.Weighted15.Shell16
end
