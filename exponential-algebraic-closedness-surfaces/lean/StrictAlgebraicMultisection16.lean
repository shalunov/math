module
public import StrictValuationPoint16
public import StrictPrincipalNormalization15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
namespace EAC.ResultI.Phase15
open Return14
variable {R S:Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S] [FaithfulSMul R S]
variable {J I:Type} [Fintype J]
/-- Any dominant finite-type affine map has a multisection over one
base principal open. The coordinates of every selected simultaneous
point satisfy fixed monic polynomials with coefficients on that open.
No generic finiteness of the original map is assumed. -/
theorem algebraic_multisection (v:J→S) (generates:adjoin R (range v)=⊤) (z:I→S):
    ∃h:R,∃hn:h≠0,∃P:I→Polynomial (Localization.Away h),(∀i,(P i).Monic)∧
    ∀τ:R→ₐ[ℂ]ℂ,∀live:τ h≠0,
    let η:=IsLocalization.Away.liftAlgHom (S:=Localization.Away h) h (isUnit_iff_ne_zero.mpr live)
    ∃ω:S→ₐ[ℂ]ℂ,(∀r,ω (algebraMap R S r)=τ r)∧∀i,(P i).eval₂ η.toRingHom (ω (z i))=0:=by
  classical
  obtain ⟨d,h,nh,g,gi,integ,comm⟩:=relative_principal_normalization v generates
  let A:=Localization.Away h
  let U:=Localization.Away (algebraMap R S h)
  let T:=MvPolynomial (Fin d) A
  letI : Algebra T U:=g.toAlgebra
  letI : Algebra.IsIntegral T U:=⟨integ⟩
  let v0:T→+*A:=MvPolynomial.eval (fun _=>0)
  choose Q mon zeros using fun i=>integ (algebraMap S U (z i))
  let P(i:I):Polynomial A:=(Q i).map v0
  refine ⟨h,nh,P,fun i=>(mon i).map v0,?_⟩
  intro τ live
  let η:A→ₐ[ℂ]ℂ:=IsLocalization.Away.liftAlgHom (S:=A) h (isUnit_iff_ne_zero.mpr live)
  have ηr(r:R):η (algebraMap R A r)=τ r:=IsLocalization.Away.lift_eq h (isUnit_iff_ne_zero.mpr live) r
  let π:T→ₐ[ℂ]ℂ:=η.comp ((aeval (R:=A) (fun _:Fin d=>(0:A))).restrictScalars ℂ)
  have π0(q:T):π q=η (v0 q):=by
    change η (aeval (fun _:Fin d=>(0:A)) q)=η (MvPolynomial.eval _ q);rw [MvPolynomial.aeval_eq_eval]
  obtain ⟨ψ,ext⟩:=integral_lift U gi π
  let f:=ψ.comp (algebraMap S U)
  have base(r:R):f (algebraMap R S r)=τ r:=by
    change ψ (algebraMap S U (algebraMap R S r))=τ r
    rw [←comm,←show algebraMap T U=g from rfl,ext,π0]
    change η (MvPolynomial.eval _ (C (algebraMap R A r)))=τ r
    rw [MvPolynomial.eval_C,ηr]
  let ω:S→ₐ[ℂ]ℂ:={f with commutes':=fun c=>by change f (algebraMap ℂ S c)=algebraMap ℂ ℂ c;rw [IsScalarTower.algebraMap_apply ℂ R S,base,τ.commutes]}
  refine ⟨ω,base,fun i=>?_⟩
  have same:ψ.comp g=η.toRingHom.comp v0:=RingHom.ext (fun x=>(ext x).trans (π0 x))
  have eq:=congrArg ψ (zeros i)
  rw [Polynomial.hom_eval₂,same,map_zero] at eq
  change ((Q i).map v0).eval₂ η.toRingHom (ψ (algebraMap S U (z i)))=0
  rwa [Polynomial.eval₂_map]
end EAC.ResultI.Phase15
end

