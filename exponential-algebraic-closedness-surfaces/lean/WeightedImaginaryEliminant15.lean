module
public import WeightedRealRootGap15
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
open Normal14 Polynomial
variable {d:ℕ}

/-- An eliminant for the imaginary part of EVERY real-base readout.
The algebra is the product of all honest root values, not a field of
germs from a chosen branch, so the certificate is simultaneous. -/
theorem imaginary_eliminant (c:BP d) (p:Polynomial (BP d)) (mon:p.Monic):
  ∃m:Polynomial (BP d),m.Monic ∧ ∀v:Fin d→ℝ,∀z:ℂ,
    let h:=MvPolynomial.eval (realBase v) c
    height p (realBase v,h*z)=0→height m (realBase v,(conj h*h)*(z-conj z))=0:=by
  let T:Type:={x : ((Fin d → ℝ) × ℂ) // height p (realBase x.1,(MvPolynomial.eval (realBase x.1) c)*x.2)=0}
  let V (x:T):=realBase x.val.1
  let z (x:T):=x.val.2
  let φ:BP d→+*(T→ℂ):=RingHom.pi fun x=>MvPolynomial.eval (V x)
  letI:Algebra (BP d) (T→ℂ):=φ.toAlgebra
  let H:=φ c;let H':=φ (ccPoly c)
  let Z:T→ℂ:=fun x=>H x*z x
  let B:T→ℂ:=fun x=>conj (Z x)
  have ev (q:Polynomial (BP d)) (R:T→ℂ) (x:T):
    q.eval₂ (algebraMap (BP d) (T→ℂ)) R x=height q (V x,R x):=by
    have h:=q.hom_eval₂ φ (Pi.evalRingHom (fun _:T=>ℂ) x) R
    change _=q.eval₂ (MvPolynomial.eval (V x)) (R x) at h
    exact h.trans (Polynomial.eval₂_eq_eval_map ..)
  have iz:IsIntegral (BP d) Z:=⟨p,mon,funext fun x=>(ev p Z x).trans x.property⟩
  have ib:IsIntegral (BP d) B:=by
    refine ⟨ccReadout p,mon.map _,funext fun x=>(ev (ccReadout p) B x).trans ?_⟩
    change height (ccReadout p) (realBase x.val.1,conj (Z x))=0
    rw [ccReadout_real,show height p (realBase x.val.1,Z x)=0 from x.property,map_zero]
  have ih:IsIntegral (BP d) H:=isIntegral_algebraMap
  have ih':IsIntegral (BP d) H':=isIntegral_algebraMap
  obtain ⟨q,mq,r⟩:=(ih'.mul iz).sub (ih.mul ib)
  refine ⟨q,mq,?_⟩
  intro v w
  dsimp only
  intro root
  let x:T:=⟨(v,w),root⟩
  have val:=ev q (H'*Z-H*B) x
  rw [r] at val
  have eq:(H'*Z-H*B) x=conj (MvPolynomial.eval (realBase v) c)*MvPolynomial.eval (realBase v) c*(w-conj w):=by
    change MvPolynomial.eval (realBase v) (ccPoly c)*(MvPolynomial.eval (realBase v) c*w)-MvPolynomial.eval (realBase v) c*conj (MvPolynomial.eval (realBase v) c*w)=_
    rw [ccPoly_real,map_mul];ring
  rw [eq] at val;exact val.symm
end EAC.ResultI.Weighted15
end
