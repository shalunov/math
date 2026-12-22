module
public import StrictGenericFibreDegree15
public import StrictResidualPoints15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {B S:Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
  [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] [Algebra B S] [FaithfulSMul B S] [IsScalarTower ℂ B S]
  {n:ℕ}
theorem normalized_generic_purity (z:Fin n→S) (gen:adjoin B (range z)=⊤) :
    ∃d:ℕ,∃h:B,h≠0 ∧ ∀τ:B→ₐ[ℂ]ℂ,τ h≠0 → PureFibre (relativeImage τ z) d := by
  obtain ⟨b,f,inj,int⟩:=exists_integral_inj_algHom_of_fg ℂ B
  let R:=MvPolynomial (Fin b) ℂ
  letI : Algebra R B:=f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R B:=IsScalarTower.of_algebraMap_eq fun c=>(f.commutes c).symm
  letI : Algebra.IsIntegral R B:=⟨int⟩
  letI : Algebra R S:=((algebraMap B S).comp f.toRingHom).toAlgebra
  letI : IsScalarTower R B S:=IsScalarTower.of_algebraMap_eq fun _=>rfl
  letI : IsScalarTower ℂ R S:=IsScalarTower.to₁₂₄ ℂ R B S
  letI : FaithfulSMul R S:=(faithfulSMul_iff_algebraMap_injective ..).mpr ((FaithfulSMul.algebraMap_injective B S).comp inj)
  obtain ⟨L,span⟩:=(inferInstance : Algebra.FiniteType ℂ S).out
  let w:↥L→S:=Subtype.val
  have genR:adjoin R (range w)=⊤ := by
    apply top_unique
    intro x _
    change x∈(adjoin R (range w)).restrictScalars ℂ
    rw [Subalgebra.restrictScalars_adjoin,show range w=(↑L:Set S) from Subtype.range_val,span,sup_top_eq]
    trivial
  obtain ⟨d,h,nh,degree⟩:=generic_fibre_degree (R:=R) (B:=B) w genR
  let hB:=f h
  refine ⟨d,hB,fun e=>nh (inj (e.trans f.map_zero.symm)),fun τ live=>?_⟩
  let U:=Localization.Away (algebraMap R S h)
  letI : IsLocalization.Away (algebraMap B S hB) U:=inferInstanceAs (IsLocalization.Away (algebraMap R S h) U)
  letI : Algebra.FiniteType ℂ U:=Algebra.FiniteType.trans (S:=S) (by infer_instance) (by infer_instance)
  rw [←relative_after_localization (U:=U) hB τ live z]
  apply pure_of_component_degrees
  · intro P hp
    exact residual_surj hB τ live z gen P hp.1.2
  · exact degree τ live
end EAC.ResultI.Return14
end
