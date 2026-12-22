module
public import ProjectiveGaussEtale15
public import Mathlib.Algebra.Polynomial.Reverse
@[expose] public section
noncomputable section
open Set Polynomial IsLocalRing
namespace EAC.ResultI.Pivot15.Pencil
variable {R K:Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]
set_option maxHeartbeats 750000
/-- For a normal local ring, an integral reciprocal of a translate
forces the ratio or its reciprocal to be regular at that point. -/
theorem comparable_of_translate (z:K) (c:R) (d:R) (eq:algebraMap R K d=(z-algebraMap R K c)⁻¹)
    (nz:z-algebraMap R K c≠0):
    z∈range (algebraMap R K) ∨ z⁻¹∈range (algebraMap R K):=by
  let f:=algebraMap R K
  have dz:f d*(z-f c)=1:=by rw [eq,inv_mul_cancel₀ nz]
  by_cases hu:IsUnit d
  · obtain ⟨u,du⟩:=hu;left;refine ⟨c+(↑u⁻¹:R),?_⟩
    have hh:f (↑u⁻¹:R)*f d=1:=by rw [←du,←map_mul,Units.inv_mul,map_one]
    have eq':f (↑u⁻¹:R)=z-f c:=calc
      _=f (↑u⁻¹:R)*(f d*(z-f c)):=by rw [dz,mul_one]
      _=z-f c:=by rw [←mul_assoc,hh,one_mul]
    rw [map_add,eq'];ring
  right
  have ue:IsUnit (1+c*d):=by
    apply (residue_ne_zero_iff_isUnit _).mp
    have d0:residue R d=0:=by simpa only [←residue_ne_zero_iff_isUnit,not_not] using hu
    simp [d0]
  obtain ⟨v,hv⟩:=ue
  refine ⟨d*(↑v⁻¹:R),?_⟩
  have h1:f (↑v⁻¹:R)*f (1+c*d)=1:=by rw [←hv,←map_mul,Units.inv_mul,map_one]
  have vval:f (1+c*d)=f d*z:=by rw [map_add,map_one,map_mul];linear_combination -dz
  rw [vval] at h1
  apply eq_inv_of_mul_eq_one_left
  rw [map_mul];linear_combination h1

theorem reciprocal_integral {z:K} (nz:z≠0) (p:R[X]) (root:aeval z p=0) (unit:IsUnit (p.coeff 0)):
    IsIntegral R z⁻¹:=by
  letI : Invertible z:=invertibleOfNonzero nz
  have rev:aeval z⁻¹ p.reverse=0:=by
    have a:=(eval₂_reverse_eq_zero_iff (algebraMap R K) z p).mpr root
    change eval₂ (algebraMap R K) z⁻¹ p.reverse=0
    simpa only [invOf_eq_inv] using a
  have lc:IsUnit p.reverse.leadingCoeff:=by
    rw [reverse_leadingCoeff,Polynomial.trailingCoeff_eq_coeff_zero unit.ne_zero];exact unit
  obtain ⟨v,eq⟩:=lc
  refine ⟨C (↑v⁻¹:R)*p.reverse,monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [←eq,Units.inv_mul]),?_⟩
  change aeval z⁻¹ (C (↑v⁻¹:R)*p.reverse)=0
  rw [map_mul,rev,mul_zero]

/-- The exact transcendental special fibre of the graph of a rational
ratio at a normal indeterminacy point. No prior resolution, smoothness
or surface crossing coordinates are needed. -/
theorem primitive_relation [Infinite (ResidueField R)] (z:K)
    (bad:z∉range (algebraMap R K)) (bad':z⁻¹∉range (algebraMap R K))
    (p:R[X]) (root:aeval z p=0):p.map (residue R)=0:=by
  by_contra ne
  have hs:∃a:ResidueField R,(p.map (residue R)).eval a≠0:=by
    by_contra! h;apply ne;apply Polynomial.funext;intro t;simpa using h t
  obtain ⟨a,av⟩:=hs;obtain ⟨c,rfl⟩:=residue_surjective a
  have uc:IsUnit (p.eval c):=(residue_ne_zero_iff_isUnit _).mp (by simpa only [eval_map_apply] using av)
  let q:=p.comp (X+C c)
  have q0:q.coeff 0=p.eval c:=by
    change (p.comp (X+C c)).coeff 0=p.eval c
    rw [coeff_zero_eq_eval_zero,eval_comp];simp
  have zc:z-algebraMap R K c≠0:=fun h=>bad ⟨c,(sub_eq_zero.mp h).symm⟩
  have qroot:aeval (z-algebraMap R K c) q=0:=by simp only [q,aeval_comp,map_add,aeval_X,aeval_C,sub_add_cancel];exact root
  obtain ⟨d,eq⟩:=(isIntegrallyClosed_iff K).mp (inferInstance:IsIntegrallyClosed R) (reciprocal_integral zc q qroot (q0.symm ▸ uc))
  exact (comparable_of_translate z c d eq zc).elim bad bad'
end EAC.ResultI.Pivot15.Pencil
end
