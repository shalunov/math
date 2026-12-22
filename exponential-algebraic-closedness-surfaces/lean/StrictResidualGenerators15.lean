module
public import StrictWidenedBase15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {B S U J:Type} [CommRing B] [CommRing S] [CommRing U] [Algebra ℂ B] [Algebra ℂ S] [Algebra ℂ U]
  [Algebra B S] [Algebra B U] [Algebra S U] [IsScalarTower ℂ B S] [IsScalarTower ℂ S U] [IsScalarTower ℂ B U]
  [IsScalarTower B S U]
theorem residual_surj (h:B) [IsLocalization.Away (algebraMap B S h) U] (τ:B→ₐ[ℂ]ℂ) (live:τ h≠0)
    (z:J→S) (gen:adjoin B (range z)=⊤) (P:Ideal U) (inc:(RingHom.ker τ.toRingHom).map (algebraMap B U)≤P) :
    Function.Surjective (aeval (R:=ℂ) (fun i=>Ideal.Quotient.mk P (algebraMap S U (z i)))) := by
  let T:=U⧸P
  let q:=Ideal.Quotient.mkₐ ℂ P
  let φ:S→ₐ[ℂ]T:=q.comp (IsScalarTower.toAlgHom ℂ S U)
  let M:=adjoin ℂ (range (fun i=>φ (z i)))
  have fixed (b:B) : φ (algebraMap B S b)=algebraMap ℂ T (τ b) := by
    let e:=b-algebraMap ℂ B (τ b)
    have zero:e∈RingHom.ker τ.toRingHom:=by change τ (b-algebraMap ℂ B (τ b))=0; rw [map_sub,τ.commutes]; exact sub_self _
    have hp:=inc (Ideal.mem_map_of_mem (algebraMap B U) zero)
    have vanish:=Ideal.Quotient.eq_zero_iff_mem.mpr hp
    change q (algebraMap B U (b-algebraMap ℂ B (τ b)))=0 at vanish
    rw [map_sub,map_sub,←IsScalarTower.algebraMap_apply ℂ B U,q.commutes] at vanish
    change q (algebraMap S U (algebraMap B S b))=_
    rwa [←IsScalarTower.algebraMap_apply B S U,←sub_eq_zero]
  have allS (s:S) : φ s∈M := by
    have hs:s∈adjoin B (range z):=gen ▸ trivial
    induction hs using adjoin_induction with
    | mem v hv => obtain ⟨i,rfl⟩:=hv; exact subset_adjoin (mem_range_self i)
    | algebraMap b => exact fixed b ▸ M.algebraMap_mem _
    | add x y hx hy ix iy => rw [map_add]; exact M.add_mem ix iy
    | mul x y hx hy ix iy => rw [map_mul]; exact M.mul_mem ix iy
  suffices M=⊤ by
    rw [←AlgHom.range_eq_top,←adjoin_range_eq_range_aeval]
    exact this
  apply top_unique; rintro x _
  obtain ⟨v,rfl⟩:=Ideal.Quotient.mk_surjective x
  obtain ⟨k,s,eq⟩:=IsLocalization.Away.surj (algebraMap B S h) v
  have t:=congrArg q eq
  rw [map_mul,map_pow] at t
  change q v*(φ (algebraMap B S h))^k=φ s at t
  rw [fixed] at t
  have unit : (algebraMap ℂ T (τ h))^k*algebraMap ℂ T ((τ h)^k)⁻¹=1 := by
    rw [←map_pow,←map_mul,mul_inv_cancel₀ (pow_ne_zero _ live),map_one]
  have eqv : q v = φ s * algebraMap ℂ T ((τ h)^k)⁻¹ := by rw [←t,mul_assoc,unit,mul_one]
  change q v∈M
  exact eqv ▸ M.mul_mem (allS s) (M.algebraMap_mem _)
end EAC.ResultI.Return14
end
