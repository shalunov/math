module
public import StrictAlgebraicMultisection16
public import Mathlib.RingTheory.Localization.Integral
@[expose] public section
noncomputable section
open Set Algebra
namespace EAC.ResultI.Phase15
open Return14
variable {R S:Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S] [FaithfulSMul R S]
variable {J I:Type} [Fintype J]
/-- Fixed coordinate equations over the ORIGINAL base, and one common
principal open on which every base point actually lifts. -/
theorem polynomial_multisection (v:J→S) (gen:adjoin R (range v)=⊤) (z:I→S):
    ∃P:I→Polynomial R,(∀i,P i≠0)∧∃h:R,h≠0∧∀τ:R→ₐ[ℂ]ℂ,τ h≠0→
      ∃ω:S→ₐ[ℂ]ℂ,(∀r,ω (algebraMap R S r)=τ r)∧∀i,(P i).eval₂ τ.toRingHom (ω (z i))=0:=by
  obtain ⟨h,nh,P,mon,choose⟩:=algebraic_multisection v gen z
  let A:=Localization.Away h
  let K:=Submonoid.powers h
  have good:K≤nonZeroDivisors R:=powers_le_nonZeroDivisors_of_noZeroDivisors nh
  letI : IsDomain A:=IsLocalization.isDomain_of_le_nonZeroDivisors A good
  let Q(i:I):Polynomial R:=IsLocalization.integerNormalization K (P i)
  have Qn(i):Q i≠0:=(IsLocalization.integerNormalization_eq_zero_iff good _).not.mpr (mon i).ne_zero
  refine ⟨Q,Qn,h,nh,fun τ live=>?_⟩
  let η:A→ₐ[ℂ]ℂ:=IsLocalization.Away.liftAlgHom (S:=A) h (isUnit_iff_ne_zero.mpr live)
  obtain ⟨ω,b,rel⟩:=choose τ live
  have same:η.toRingHom.comp (algebraMap R A)=τ.toRingHom:=RingHom.ext (IsLocalization.Away.lift_eq h (isUnit_iff_ne_zero.mpr live))
  refine ⟨ω,b,fun i=>?_⟩
  have pass:=IsLocalization.integerNormalization_eval₂_eq_zero K η.toRingHom (P i) (rel i)
  rwa [same] at pass
end EAC.ResultI.Phase15
end

