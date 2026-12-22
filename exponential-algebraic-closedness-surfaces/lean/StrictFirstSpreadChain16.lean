module
public import StrictFirstCurveSystem16
public import WeightedSpatialJetReadout16
@[expose] public section
noncomputable section
open Set Filter Algebra Polynomial
namespace EAC.ResultI.Weighted15.Leaf16.First
open Spread
variable {K M:Type} [Field K] [CommRing M] [CharZero K]
theorem abstract_chain_zero (φ:K→+*M)(d:K→M)(add:∀x y,d (x+y)=d x+d y)
    (mul:∀x y,d (x*y)=φ x*d y+φ y*d x)(S:Subfield K)(zero:∀a∈S,d a=0)
    (a:K)(alg:IsAlgebraic S a):d a=0:=by
  have chain(p:S[X]):d (aeval a p)=φ (aeval a p.derivative)*d a:=by
    induction p using Polynomial.induction_on with
    | C c=>rw [aeval_C,derivative_C,map_zero,map_zero,zero_mul];exact zero _ c.property
    | add p q hp hq=>rw [map_add,add,hp,hq,map_add,map_add,map_add,add_mul]
    | monomial n c ih=>
      rw [pow_succ,←mul_assoc,derivative_mul,derivative_X,mul_one,map_add,map_mul (aeval a) _ X,map_mul (aeval a) _ X,aeval_X,map_add,map_mul φ,mul,ih];ring
  let p:=minpoly S a
  have nz:aeval a p.derivative≠0:=Separable.aeval_derivative_ne_zero (minpoly.irreducible alg.isIntegral).separable (minpoly.aeval S a)
  have id:=chain p
  rw [show aeval a p=0 from minpoly.aeval S a,zero _ S.zero_mem] at id
  have h:=congrArg (fun v=>φ ((aeval a p.derivative)⁻¹)*v) id
  simp only [mul_zero,←mul_assoc,←map_mul,inv_mul_cancel₀ nz,map_one,one_mul] at h
  exact h.symm
variable {R F E I:Type}[CommRing R][IsDomain R][Field F][Field E][Algebra F K][Algebra ℂ E]
theorem spread_algebraic (σ:I→R→+*E){g:R→+*K}(P:∀a:K,Display g a)(inj:Function.Injective g)
    (δ:Derivation F K K)(D:I→Derivation ℂ E E)(speed:I→E)
    (S:Subfield K)(correct:∀a∈S,CorrectAt σ P δ D speed a)(a:K)(alg:IsAlgebraic S a):
    CorrectAt σ P δ D speed a:=by
  let φ:=readGerm σ P inj
  let d:K→Germ (goodFilter σ) E:=fun x=>Germ.ofFun (fun i=>D i (spec σ P i x)-speed i*spec σ P i (δ x))
  have add(x y):d (x+y)=d x+d y:=by
    apply Germ.coe_eq.mpr
    filter_upwards [spec_add σ P inj x y,spec_add σ P inj (δ x) (δ y)] with i h he
    change D i (spec σ P i (x+y))-speed i*spec σ P i (δ (x+y))=_
    rw [h,map_add,map_add,he];ring
  have mul(x y):d (x*y)=φ x*d y+φ y*d x:=by
    apply Germ.coe_eq.mpr
    filter_upwards [spec_mul σ P inj x y,spec_add σ P inj (x*δ y) (y*δ x),
      spec_mul σ P inj x (δ y),spec_mul σ P inj y (δ x)] with i h he h₁ h₂
    change D i (spec σ P i (x*y))-speed i*spec σ P i (δ (x*y))=_
    rw [h,Derivation.leibniz,Derivation.leibniz];simp only [smul_eq_mul];rw [he,h₁,h₂];ring
  have iff(x):d x=0 ↔ CorrectAt σ P δ D speed x:=by
    change (Germ.ofFun _=Germ.ofFun (fun _=> (0:E)))↔_
    rw [Germ.coe_eq];exact eventually_congr (Eventually.of_forall fun i=>sub_eq_zero)
  exact (iff a).mp (abstract_chain_zero φ d add mul S (fun x hx=>(iff x).mpr (correct x hx)) a alg)
end EAC.ResultI.Weighted15.Leaf16.First
end


