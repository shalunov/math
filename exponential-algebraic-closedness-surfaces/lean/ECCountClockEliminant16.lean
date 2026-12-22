module
public import ECCountUnscaledEtale16
public import WeightedLeafSource16
@[expose] public section
noncomputable section
open Set Algebra Cardinal Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Normal14 Phase15 Return14 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{d:ℕ}
theorem eliminant_divides (small:trdeg ℂ R≤d)(z:Fin d→R)(fr:AlgebraicIndependent ℂ z)(a:R)(na:a≠0):
    ∃T:BP d,T≠0 ∧ ∃h:R,MvPolynomial.aeval z T=a*h:=by
  classical
  obtain ⟨P,zero,live⟩:=original_simple_relation small z fr a
  have pn:P≠0:=by intro p;apply live;simp [p,algHeight]
  let good (i:ℕ):= ∃P:Polynomial (BP d),P≠0∧algHeight z a P=0∧P.natDegree=i
  have ex:∃i,good i:=⟨_,P,pn,zero,rfl⟩
  obtain ⟨Q,qn,rz,dg⟩:=Nat.find_spec ex
  have dec:∀P:Polynomial (BP d),algHeight z a (X*P)=a*algHeight z a P:=by
    intro p;simp [algHeight]
  have nz:Q.coeff 0≠0:=by
    intro loss;obtain ⟨B,eq⟩:=Polynomial.X_dvd_iff.mpr loss
    have bn:B≠0:=by intro b;exact qn (by simp [eq,b])
    have bz:algHeight z a B=0:=by rw [eq,dec,mul_eq_zero] at rz;exact rz.resolve_left na
    have less:B.natDegree<Nat.find ex:=by rw [←dg,eq,natDegree_mul X_ne_zero bn,natDegree_X];omega
    exact Nat.find_min ex less ⟨B,bn,bz,rfl⟩
  refine ⟨Q.coeff 0,nz,-algHeight z a Q.divX,?_⟩
  have erel:=congrArg (algHeight z a) (X_mul_divX_add Q)
  rw [rz] at erel
  change algHeight z a (X*Q.divX+C (Q.coeff 0))=0 at erel
  have eq:a*algHeight z a Q.divX + MvPolynomial.aeval z (Q.coeff 0)=0:=by
    simpa only [algHeight,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,AlgHom.toRingHom_eq_coe,RingHom.coe_coe] using erel
  linear_combination eq
theorem original_clock_eliminant {n:ℕ}{V:Set (Point n)}(sf:Surface V)(w:WeightedContact V)(base:w.onBase)
    (p:Polynomial (CoordRing (addClosure V)))(np:p≠0):
    ∃f:BP 3,f≠0∧∃h:Polynomial (CoordRing (addClosure V)),MvPolynomial.aeval (paramPoly w (addClosure V)) f=p*h:=by
  let S:=addClosure V
  let pr:=Pivot15.additive_prime sf.1.2.1
  letI:(coordIdeal S).IsPrime:=coordPrime _ pr
  have small:trdeg ℂ (CoordRing S)≤2:=coordinate_degree S pr (Pivot15.additive_upper sf.2.2.2)
  have sm:trdeg ℂ (Polynomial (CoordRing S))≤3:=by
    rw [←trdeg_add_eq ℂ (CoordRing S),Polynomial.trdeg_of_isDomain]
    exact_mod_cast add_le_add_left small 1
  exact eliminant_divides sm _ (Leaf16.physical_parameters_free sf w base) p np
end EAC.ResultI.Weighted15.Block16
end
