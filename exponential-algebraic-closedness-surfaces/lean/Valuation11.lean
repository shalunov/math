module
public import Pole11
@[expose] public section
noncomputable section
open Polynomial Differential
namespace EAC.ResultI.Count.HP.Path.Residue.Line
variable {k F : Type} [Field k] [Field F] [Algebra k F] {t : F} [Differential F]
    (h : Line k t) (d : Std k t) {r : F →ₗ[k] k} (one : r (t⁻¹) = 1)
    (van : ∀ x ∈ reg k t, r x = 0)

include h d one van in
theorem poly_order {q : k[X]} (hq : aeval t q ≠ 0) :
    r (logDeriv (aeval t q)) = (q.rootMultiplicity 0 : k) := by
  obtain ⟨p,hp,e⟩ := factor (q := q) (fun hz => hq (by rw [hz,map_zero]))
  let m := q.rootMultiplicity 0
  have hu : r (logDeriv (aeval t p)) = 0 := by
    apply van
    rw [logDeriv,d p,div_eq_mul_inv]
    exact (reg k t).mul_mem (reg_pol _ _) (h.reg_inv hp)
  have he : aeval t q = t^m * aeval t p := by
    conv_lhs => rw [e,map_mul,map_pow,aeval_X]
  rw [he,logDeriv_mul _ _ (pow_ne_zero _ h.nz) (h.val_nz hp),map_add,hu,add_zero,
    logDeriv_pow,← nsmul_eq_mul,map_nsmul,logDeriv,dt d,one_div,one,nsmul_eq_mul,mul_one]

include h d one van in
theorem fraction_order {p q : k[X]} (hp : aeval t p ≠ 0) (hq : aeval t q ≠ 0) :
    r (logDeriv (aeval t p / aeval t q)) =
      (((p.rootMultiplicity 0 : ℤ) - (q.rootMultiplicity 0 : ℤ) : ℤ) : k) := by
  rw [logDeriv_div _ _ hp hq,map_sub,h.poly_order d one van hp,h.poly_order d one van hq]
  simp

include h d in
theorem rational_residue [CharZero k] :
    ∃ r : F →ₗ[k] k, r (t⁻¹) = 1 ∧ (∀ x : F, r (deriv x) = 0) ∧
    ∀ x : F, x ≠ 0 → ∃ m : ℤ, r (logDeriv x) = m := by
  obtain ⟨r,one,exactD,van⟩ := h.residue d
  refine ⟨r,one,exactD,fun x hx => ?_⟩
  obtain ⟨p,q,hq,he⟩ := h.rep x
  have hp : aeval t p ≠ 0 := he ▸ mul_ne_zero hx hq
  rw [(eq_div_iff hq).mpr he]
  exact ⟨_,h.fraction_order d one van hp hq⟩
end EAC.ResultI.Count.HP.Path.Residue.Line
end
