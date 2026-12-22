module
public import WeightedLeafSymbolicClock16
public import Mathlib.Algebra.Polynomial.Lifts
@[expose] public section
noncomputable section
open Set Polynomial Algebra
namespace EAC.ResultI.Weighted15.Leaf16.Clock
variable {K:Type}[Field K][Algebra ℂ K]
def mapTime {L:Type}[Field L][Algebra ℂ L](φ:K→ₐ[ℂ]L):T K→ₐ[ℂ]T L:=
  IsFractionRing.liftAlgHom (K:=T K) (show Function.Injective ((IsScalarTower.toAlgHom ℂ L[X] (T L)).comp (Polynomial.mapAlgHom φ)) from
    (IsFractionRing.injective L[X] (T L)).comp (Polynomial.map_injective φ.toRingHom φ.injective))
theorem map_inc {L:Type}[Field L][Algebra ℂ L](φ:K→ₐ[ℂ]L)(p:K[X]):mapTime φ (inc p)=inc (p.map φ):=by
  apply IsFractionRing.lift_algebraMap
  exact (IsFractionRing.injective L[X] (T L)).comp (Polynomial.map_injective φ.toRingHom φ.injective)
theorem constants_time (δ:Derivation ℂ K K)(constant:∀z:K,δ z=0→∃c:ℂ,z=algebraMap ℂ K c)
    (Δ:Derivation ℂ (T K) (T K))(ext:∀p:K[X],Δ (inc p)=inc (pder δ p))(a:T K)(zero:Δ a=0):
    ∃c:T ℂ,a=mapTime (Algebra.ofId ℂ K) c:=by
  classical
  let P(n:ℕ):=∃p q:K[X],q.Monic ∧a*inc q=inc p∧q.natDegree=n
  have ex:∃n,P n:=by obtain ⟨p,q,m,e⟩:=fraction_monic a;exact ⟨_,p,q,m,e,rfl⟩
  obtain ⟨p,q,mon,rel,degree⟩:=Nat.find_spec ex
  have drel:a*inc (pder δ q)=inc (pder δ p):=by
    have v:=congrArg Δ rel
    simpa only [Derivation.leibniz,ext,smul_eq_mul,zero,mul_zero,add_zero] using v
  have dq:pder δ q=0:=by
    by_contra nz
    let c:=C (pder δ q).leadingCoeff⁻¹
    have rep:P (((pder δ q)*c).natDegree):=by
      refine ⟨(pder δ p)*c,(pder δ q)*c,monic_mul_leadingCoeff_inv nz,?_,rfl⟩
      change a*algebraMap K[X] (T K) (_*c)=algebraMap K[X] (T K) (_*c)
      rw [map_mul,map_mul,←mul_assoc];exact congrArg (fun u=>u*inc c) drel
    have bad:=(Nat.find_min' ex rep).trans (natDegree_mul_C_le _ _)
    exact (zero_pder_of_monic δ q mon nz).not_ge (degree ▸ bad)
  have dp:pder δ p=0:=by
    apply inc_inj (K:=K)
    rw [←drel,dq];change a*algebraMap K[X] (T K) 0=algebraMap K[X] (T K) 0;simp
  let f:=algebraMap ℂ K
  have lift(r:K[X])(h:pder δ r=0):∃t:ℂ[X],t.map f=r:=by
    apply (lifts_iff_coeff_lifts r).mpr
    intro i;have zer:=congrArg (fun h:K[X]=>h.coeff i) h
    rw [pder_coeff,coeff_zero] at zer
    obtain ⟨c,hc⟩:=constant _ zer;exact ⟨c,hc.symm⟩
  obtain ⟨u,uv⟩:=lift p dp;obtain ⟨v,vv⟩:=lift q dq
  refine ⟨inc u/inc v,?_⟩
  rw [map_div₀,map_inc,map_inc]
  change a=inc (u.map f)/inc (v.map f);rw [uv,vv]
  apply (eq_div_iff _).mpr rel
  exact fun z=>mon.ne_zero (inc_inj (K:=K) (z.trans (map_zero (algebraMap K[X] (T K))).symm))
end EAC.ResultI.Weighted15.Leaf16.Clock
end
