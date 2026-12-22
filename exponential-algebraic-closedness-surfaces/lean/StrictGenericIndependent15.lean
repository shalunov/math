module
public import StrictNormalizationRank15
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {B S:Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] [Algebra B S] [IsScalarTower ℂ B S] {n d:ℕ}
def fibreProjection (z:Fin n→S) (s:Fin d→Fin n) : MvPolynomial (Fin d) B→ₐ[ℂ]S :=
  (aeval (fun i=>z (s i))).restrictScalars ℂ

theorem fibre_projection_iff (z:Fin n→S) (s:Fin d→Fin n) (τ:B→ₐ[ℂ]ℂ) (x:Vec d) :
    (∃ω:S→ₐ[ℂ]ℂ,ω.comp (fibreProjection (B:=B) z s)=tuplePlace τ x) ↔
      ∃v∈relativeImage τ z, (fun i=>v (s i))=x := by
  have base (ω:S→ₐ[ℂ]ℂ) : restrictPlace (ω.comp (fibreProjection (B:=B) z s))=ω.comp (IsScalarTower.toAlgHom ℂ B S) := by
    ext b
    change ω (aeval (fun i=>z (s i)) (C b))=_
    rw [aeval_C];rfl
  have slots (ω:S→ₐ[ℂ]ℂ) : slot (ω.comp (fibreProjection (B:=B) z s))=fun i=>ω (z (s i)) := by
    funext i;change ω (aeval (fun j=>z (s j)) (X i))=_;rw [aeval_X]
  constructor
  · rintro ⟨ω,e⟩
    refine ⟨fun i=>ω (z i),⟨ω,?_,rfl⟩,?_⟩
    · rw [←base,e,tuple_restrict]
    · rw [←slots,e,tuple_slot]
  · rintro ⟨v,⟨ω,over,rfl⟩,eq⟩
    exact ⟨ω,by rw [←recover_tuple (ω.comp _),base,slots,over,eq]⟩

theorem polynomial_live_slot (P:MvPolynomial (Fin d) B) (np:P≠0) :
    ∃h:B,h≠0 ∧ ∀τ:B→ₐ[ℂ]ℂ,τ h≠0 → map τ.toRingHom P≠0 := by
  obtain ⟨s,mem⟩:=Finset.nonempty_iff_ne_empty.mpr (by simpa using np : P.support≠∅)
  refine ⟨P.coeff s,mem_support_iff.mp mem,fun τ live eq=>live ?_⟩
  have h:=congrArg (fun Q:MvPolynomial (Fin d) ℂ=>Q.coeff s) eq
  rw [coeff_map] at h; exact h

theorem generic_projected_dominance (z:Fin n→S) (s:Fin d→Fin n) :
    ∃h:B,h≠0 ∧ ∀τ:B→ₐ[ℂ]ℂ,τ h≠0 →
    (Dominant (relativeImage τ z) (fun v i=>v (s i)) ↔ AlgebraicIndependent B (fun i=>z (s i))) := by
  let F:=fibreProjection (B:=B) z s
  by_cases ind:AlgebraicIndependent B (fun i=>z (s i))
  · letI : Algebra.FiniteType ℂ (MvPolynomial (Fin d) B):=Algebra.FiniteType.trans (S:=B) inferInstance inferInstance
    letI : IsNoetherianRing B:=Algebra.FiniteType.isNoetherianRing ℂ B
    obtain ⟨D,nD,onto⟩:=onto_open F (algebraicIndependent_iff_injective_aeval.mp ind)
    obtain ⟨h,nh,preserve⟩:=polynomial_live_slot D nD
    refine ⟨h,nh,fun τ live=>⟨fun _=>ind,fun _ f hf van x=>?_⟩⟩
    obtain ⟨G,ef⟩:=as_polynomial hf
    let P:=map τ.toRingHom D
    have zero:G*P=0 := by
      apply MvPolynomial.funext
      intro v
      simp only [map_mul,map_zero]
      by_cases xv:eval v P=0
      · simp [xv]
      · obtain ⟨y,mem,sy⟩:=(fibre_projection_iff z s τ v).mp (onto (tuplePlace τ v) (show tuplePlace τ v D≠0 from xv))
        rw [←ef,←sy,van y mem,zero_mul]
    have gone: G=0:=(mul_eq_zero.mp zero).resolve_right (preserve τ live)
    rw [ef,gone,map_zero]
  · obtain ⟨P,zero,np⟩:=not_forall.mp (mt algebraicIndependent_iff.mpr ind) |>.imp (fun P e=>not_imp.mp e)
    obtain ⟨h,nh,preserve⟩:=polynomial_live_slot P np
    refine ⟨h,nh,fun τ live=>⟨fun dom=>False.elim (preserve τ live ?_),fun hi=>False.elim (ind hi)⟩⟩
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    apply dom _ (poly_eval _)
    rintro v mem
    obtain ⟨ω,over⟩:=(fibre_projection_iff z s τ (fun i=>v (s i))).mpr ⟨v,mem,rfl⟩
    change tuplePlace τ (fun i=>v (s i)) P=0
    rw [←over]; change ω (aeval (fun i=>z (s i)) P)=0
    rw [zero,map_zero]
end EAC.ResultI.Return14
end
