module
public import StrictResidualGenerators15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {B S U:Type} [CommRing B] [CommRing S] [CommRing U] [Algebra ℂ B] [Algebra ℂ S] [Algebra ℂ U]
    [Algebra B S] [Algebra S U] [Algebra B U] [IsScalarTower ℂ B S] [IsScalarTower ℂ S U]
    [IsScalarTower B S U] [IsScalarTower ℂ B U] {n:ℕ}
def relativeImage (τ:B→ₐ[ℂ]ℂ) (z:Fin n→S) : Set (Vec n) :=
  {v | ∃ω:S→ₐ[ℂ]ℂ,ω.comp (IsScalarTower.toAlgHom ℂ B S)=τ ∧ (fun i=>ω (z i))=v}
theorem ker_to_place (τ:B→ₐ[ℂ]ℂ) (ω:U→ₐ[ℂ]ℂ) :
    (RingHom.ker τ.toRingHom).map (algebraMap B U)≤RingHom.ker ω.toRingHom ↔
    (∀b,ω (algebraMap B U b)=τ b) := by
  rw [Ideal.map_le_iff_le_comap]
  constructor
  · intro k b
    have v:b-algebraMap ℂ B (τ b)∈RingHom.ker τ.toRingHom:=by change τ (b-algebraMap ℂ B (τ b))=0; simp
    have h:=k v
    change ω (algebraMap B U (b-algebraMap ℂ B (τ b)))=0 at h
    rw [map_sub,map_sub,←IsScalarTower.algebraMap_apply ℂ B U,ω.commutes] at h
    exact sub_eq_zero.mp h
  · intro all b inker
    exact (all b).trans inker
theorem relative_after_localization (h:B) [IsLocalization.Away (algebraMap B S h) U] (τ:B→ₐ[ℂ]ℂ)
    (nz:τ h≠0) (z:Fin n→S) :
    idealPoints ((RingHom.ker τ.toRingHom).map (algebraMap B U)) (fun i=>algebraMap S U (z i))=
    relativeImage τ z := by
  ext v
  constructor
  · rintro ⟨ω,kill,ev⟩
    refine ⟨ω.comp (IsScalarTower.toAlgHom ℂ S U),?_,ev⟩
    ext b
    change ω (algebraMap S U (algebraMap B S b))=τ b
    rw [←IsScalarTower.algebraMap_apply]
    exact (ker_to_place τ ω).mp kill b
  · rintro ⟨ω,over,ev⟩
    have eq (b:B): ω (algebraMap B S b)=τ b := DFunLike.congr_fun over b
    have un : IsUnit (ω (algebraMap B S h)):=isUnit_iff_ne_zero.mpr (eq h ▸ nz)
    let η:=IsLocalization.Away.liftAlgHom (S:=U) (algebraMap B S h) un
    have ex (s:S) : η (algebraMap S U s)=ω s:=IsLocalization.Away.lift_eq _ un s
    refine ⟨η,(ker_to_place τ η).mpr (fun b=>?_),?_⟩
    · rw [IsScalarTower.algebraMap_apply B S U,ex,eq]
    · simpa only [ex] using ev
end EAC.ResultI.Return14
end
