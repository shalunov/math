module
public import StrictFractionDerivation15
public import Mathlib.RingTheory.Derivation.MapCoeffs
@[expose] public section
noncomputable section
open Polynomial Algebra
namespace EAC.ResultI.Weighted15.Leaf16.Clock
open StrictCone.Freeze15
variable {K:Type}[Field K][Algebra ℂ K]
abbrev T (K:Type)[Field K]:=FractionRing K[X]
def inc (p:K[X]):T K:=algebraMap K[X] (T K) p
def pder (δ:Derivation ℂ K K):Derivation ℂ K[X] K[X]:=PolynomialModule.equivPolynomialSelf.toLinearMap.compDer δ.mapCoeffs
@[simp] theorem pder_coeff (δ:Derivation ℂ K K)(p:K[X])(i):((pder δ p).coeff i)=δ (p.coeff i):=rfl
theorem time_derivation (δ:Derivation ℂ K K):
    ∃Δ:Derivation ℂ (T K) (T K),∀p:K[X],Δ (inc p)=inc (pder δ p):=fraction_derivation (F:=T K) (pder δ)
theorem inc_inj:Function.Injective (@inc K _):=IsFractionRing.injective K[X] (T K)
theorem zero_pder_of_monic (δ:Derivation ℂ K K)(q:K[X])(mon:q.Monic)(ne:pder δ q≠0):
    (pder δ q).natDegree <q.natDegree:=by
  apply (natDegree_lt_iff_degree_lt ne).mpr
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro j hj
  rw [pder_coeff]
  rcases hj.eq_or_lt with eq|gt
  · rw [←eq,coeff_natDegree,mon.leadingCoeff,Derivation.map_one_eq_zero]
  · rw [coeff_eq_zero_of_natDegree_lt gt,map_zero]
theorem fraction_monic (a:T K):∃p q:K[X],q.Monic ∧a*inc q=inc p:=by
  obtain ⟨p,q,qh,eq⟩:=IsFractionRing.div_surjective K[X] a
  have nz:q≠0:=mem_nonZeroDivisors_iff_ne_zero.mp qh
  let c:=C q.leadingCoeff⁻¹
  have mon:(q*c).Monic:=monic_mul_leadingCoeff_inv nz
  refine ⟨p*c,q*c,mon,?_⟩
  change a*algebraMap _ _ (q*c)=algebraMap _ _ (p*c)
  rw [map_mul,map_mul,←mul_assoc,←eq]
  have nq:algebraMap K[X] (T K) q≠0:=fun h=>nz ((IsFractionRing.injective K[X] (T K)) (h.trans (map_zero _).symm))
  rw [div_mul_cancel₀ _ nq]
end EAC.ResultI.Weighted15.Leaf16.Clock
end
