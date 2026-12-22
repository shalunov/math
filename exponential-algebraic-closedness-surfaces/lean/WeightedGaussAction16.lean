module
public import WeightedComponentImage16
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15
open Normal14 Return14
variable {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
variable {L E:Type} [Field L] [Algebra ℂ L] [Field E] [Algebra ℂ E] {n:ℕ}
theorem scale_polynomial_relation (w:Fin n→ℕ)(coeff:Fin n→L)(j:Polynomial L→ₐ[ℂ]E)(inj:Function.Injective j)
    (x:Fin n→E)(val:∀i,x i=j (Polynomial.C (coeff i)*Polynomial.X^(w i)))
    (P:BP n)(z:aeval x P=0)(t:ℂ):aeval (fun i=>algebraMap ℂ E (t^w i)*x i) P=0:=by
  let p:Fin n→Polynomial L:=fun i=>Polynomial.C (coeff i)*Polynomial.X^(w i)
  have e:j∘p=x:=funext (fun i=>(val i).symm)
  have zero:aeval p P=0:=inj ((comp_aeval_apply p j P).trans (show aeval (j∘p) P=j 0 by rw [e,z,map_zero]))
  let φ:(Polynomial L)→ₐ[ℂ](Polynomial L):=(Polynomial.aeval (Polynomial.C (algebraMap ℂ L t)*Polynomial.X)).restrictScalars ℂ
  have h (i):φ (p i)=algebraMap ℂ (Polynomial L) (t^w i)*p i:=by
    change Polynomial.aeval _ (Polynomial.C (coeff i)*Polynomial.X^(w i))=_
    simp only [map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,mul_pow,p,Polynomial.algebraMap_apply,Algebra.algebraMap_self_apply];ring
  have rows:(j.comp φ)∘p=(fun i=>algebraMap ℂ E (t^w i)*x i):=by
    funext i;change j (φ (p i))=_
    rw [h,map_mul,j.commutes,←val]
  have eq:=congrArg (j.comp φ) zero
  rw [comp_aeval_apply,map_zero] at eq
  change aeval ((j.comp φ)∘p) P=0 at eq;rwa [rows] at eq

theorem gauss_component_action (θ:A→ₐ[ℂ]E) (c:Fin n→A) (w:Fin n→ℕ)
    (coeff:Fin n→L)(j:Polynomial L→ₐ[ℂ]E)(inj:Function.Injective j)
    (val:∀i,θ (c i)=j (Polynomial.C (coeff i)*Polynomial.X^(w i)))
    (pr:ClosedPrime (componentImage (RingHom.ker θ.toRingHom) c)):
    ∀x∈componentImage (RingHom.ker θ.toRingHom) c,∀t:ℂ,t≠0→weightScale w t x∈componentImage (RingHom.ker θ.toRingHom) c:=by
  let Q:=RingHom.ker θ.toRingHom;letI:Q.IsPrime:=RingHom.ker_isPrime _
  rintro _ ⟨τ,τq,rfl⟩ t _;apply pr.2.1
  intro f pf vanish
  obtain ⟨P,eq⟩:=as_polynomial pf
  have mem:aeval c P∈Q:=by
    rw [←placeIdeal_primeVariety Q];intro η h
    rw [comp_aeval_apply,aeval_eq_eval];exact (eq _).symm.trans (vanish _ ⟨η,h,rfl⟩)
  have v:aeval (θ∘c) P=0:=(comp_aeval_apply c θ P).symm.trans mem
  let d:=fun i=>algebraMap ℂ A (t^w i)*c i
  have idθ:θ∘d=fun i=>algebraMap ℂ E (t^w i)*θ (c i):=by funext i;simp [d]
  have inQ:aeval d P∈Q:=by
    change θ (aeval d P)=0
    rw [comp_aeval_apply];change aeval (θ∘d) P=0;rw [idθ]
    exact scale_polynomial_relation w coeff j inj (θ∘c) val P v t
  have e:=τq _ inQ
  rw [comp_aeval_apply,aeval_eq_eval] at e
  have idτ:(fun i=>τ (d i))=weightScale w t (τ∘c):=by funext i;simp [d,weightScale]
  rwa [eq,←idτ]
end EAC.ResultI.Weighted15
end
