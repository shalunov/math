module
public import ProjectivePencilCrossing15
public import ProjectiveGaussContact15
@[expose] public section
noncomputable section
open Set Polynomial IsLocalRing IsDiscreteValuationRing Algebra
namespace EAC.ResultI.Pivot15.Pencil
open Weighted15 Gauss
variable {D:Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra ℂ D]

private theorem pow_second {L:Type} [Field L] [Algebra ℂ L] (n:ℕ) (x r:L)
    (ind:AlgebraicIndependent ℂ (![x,r]:Fin 2→L)):
    AlgebraicIndependent ℂ (![x,x^n*r]:Fin 2→L):=by
  induction n with
  | zero=>simpa using ind
  | succ n ih=>
    have hh:=multiply_second ih
    simpa only [pow_succ',mul_assoc] using hh

theorem mixed_dilation {k:ℕ} (kp:0<k) (l:ℕ) (a b:ResidueField D)
    (a0:a≠0) (tr:Transcendental ℂ (b/a^l)):
    AlgebraicIndependent ℂ (![coeffMap D a*(fibreVar D)^k,coeffMap D b*(fibreVar D)^(k*l)]:Fin 2→(cut D).ResidueField):=by
  let L:=ResidueField D;let F:=(cut D).ResidueField
  letI : Algebra L F:=(coeffMap D).toAlgebra
  letI : IsScalarTower ℂ L F:=IsScalarTower.of_algebraMap_eq fun c=>(tower_base (D:=D) c).symm
  let f:L[X]→ₐ[L]F:=⟨fibrePoly D,fun _=>rfl⟩
  have xt:Transcendental L (fibreVar D):=by
    rw [←fibre_var];exact fun alg=>(transcendental_X L) ((isAlgebraic_algHom_iff f (fibre_inj D)).mp alg)
  let x:=coeffMap D a*(fibreVar D)^k
  have tx:Transcendental L x:=by
    intro h;apply xt.pow kp
    have co:IsAlgebraic L (algebraMap L F a⁻¹):=isAlgebraic_algebraMap _
    have eq:algebraMap L F a⁻¹*x=(fibreVar D)^k:=by
      change coeffMap D a⁻¹*(coeffMap D a*(fibreVar D)^k)=_
      rw [←mul_assoc,←map_mul,inv_mul_cancel₀ a0,map_one,one_mul]
    exact eq ▸ co.mul h
  have hr:AlgebraicIndependent ℂ (fun _:Unit=>b/a^l):=algebraicIndependent_unique_type_iff.mpr tr
  have hx:AlgebraicIndependent L (fun _:Unit=>x):=algebraicIndependent_unique_type_iff.mpr tx
  let j:Fin 2→Unit⊕Unit:=![Sum.inl (),Sum.inr ()]
  have ji:Function.Injective j:=by intro i q h;fin_cases i <;>fin_cases q <;>first|rfl|contradiction
  have ind:AlgebraicIndependent ℂ (![x,algebraMap L F (b/a^l)]:Fin 2→F):=by
    convert (hr.sumElim_comp hx).comp j ji using 1
    funext i;fin_cases i <;>rfl
  have eq:x^l*algebraMap L F (b/a^l)=coeffMap D b*(fibreVar D)^(k*l):=by
    change (coeffMap D a * (fibreVar D)^k)^l*coeffMap D (b/a^l)=_
    rw [mul_pow,←pow_mul,mul_right_comm,←map_pow,←map_mul,show a^l*(b/a^l)=b by field_simp]
  exact eq ▸ pow_second l x _ ind

/-- At the genuine exceptional prime, q^l=s*h with h special
transcendental. These are the two normalized chart pivots in the
actual DVR, and produce independent slow and fast dilation limits. -/
theorem ratio_orders (s q h:D) (l:ℕ) (lh:2<l) (sn:s≠0) (s0:residue D s=0)
    (rel:q^l=s*h) (tr:Transcendental ℂ (residue D h)) (π:D) (irr:Irreducible π):
    ∃k:ℕ,0<k ∧ 2*k<k*l ∧ ∃a b:Dˣ,q=(a:D)*π^k ∧ s=(b:D)*π^(k*l) ∧
    AlgebraicIndependent ℂ (![coeffMap D (residue D (↑a⁻¹:D))*(fibreVar D)^k,
      coeffMap D (residue D (↑b⁻¹:D))*(fibreVar D)^(k*l)]:Fin 2→(cut D).ResidueField):=by
  have h0:residue D h≠0:=fun e=>tr (e ▸ (show IsAlgebraic ℂ (0:ResidueField D) from isAlgebraic_zero))
  have hu:IsUnit h:=(residue_ne_zero_iff_isUnit _).mp h0
  have qn:q≠0:=by intro e;have v:=rel;rw [e,zero_pow (by omega : l≠0)] at v;exact (mul_ne_zero sn hu.ne_zero) v.symm
  have q0:residue D q=0:=by
    have eq:=congrArg (residue D) rel;rw [map_mul,map_pow,s0,zero_mul] at eq
    exact (pow_eq_zero_iff (by omega : l≠0)).mp eq
  obtain ⟨k,a,qa⟩:=eq_unit_mul_pow_irreducible qn irr
  obtain ⟨m,b,sb⟩:=eq_unit_mul_pow_irreducible sn irr
  have pa:=addVal_def q a irr k qa
  have ps:=addVal_def s b irr m sb
  have pos:=positive_order ((residue_eq_zero_iff q).mp q0)
  rw [pa] at pos
  have kp:0<k:=by exact_mod_cast pos
  have qv:=congrArg (addVal D) rel
  rw [addVal_mul,addVal_pow,pa,ps,addVal_eq_zero_iff.mpr hu,add_zero,nsmul_eq_mul] at qv
  have mk:m=k*l:=by exact_mod_cast (qv.symm.trans (mul_comm ..))
  subst m
  have units:(a:D)^l=(b:D)*h:=by
    rw [qa,sb,mul_pow,←pow_mul] at rel
    apply mul_right_cancel₀ (pow_ne_zero (k*l) irr.ne_zero)
    exact rel.trans (mul_right_comm (b:D) _ h)
  have r (v:Dˣ):(residue D (↑v⁻¹:D))=(residue D (v:D))⁻¹:=by
    apply mul_left_cancel₀ (v.isUnit.map (residue D)).ne_zero
    rw [←map_mul,Units.mul_inv,map_one,mul_inv_cancel₀ (v.isUnit.map _).ne_zero]
  have eq:residue D (↑b⁻¹:D)/(residue D (↑a⁻¹:D))^l=residue D h:=by
    rw [r,r,inv_pow]
    have t:=congrArg (residue D) units
    rw [map_pow,map_mul] at t
    rw [div_inv_eq_mul,t,←mul_assoc,inv_mul_cancel₀ (b.isUnit.map _).ne_zero,one_mul]
  exact ⟨k,kp,by nlinarith [Nat.mul_le_mul_left k (show 3≤l by omega)],a,b,qa,sb,
    mixed_dilation kp l _ _ (a⁻¹.isUnit.map (residue D)).ne_zero (eq ▸ tr)⟩
end EAC.ResultI.Pivot15.Pencil
end
