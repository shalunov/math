module
public import Steiner.Reduction

@[expose] public section

noncomputable section
namespace Steiner.Arithmetic
open Polynomial Elim IntermediateField

lemma f19_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (f19 X).map φ = f19 X := by
  change (mapRingHom φ) (f19 X) = f19 X
  simp [f19]

lemma unscale {R : Type*} [Field R] {p : R[X]} (hz : p ≠ 0)
    (hs : (integralNormalization p).Splits) : p.Splits := by
  have h := hs.mul (Splits.C p.leadingCoeff)
  rw [integralNormalization_mul_C_leadingCoeff] at h
  have he := h.scaleRoots p.leadingCoeff⁻¹
  rw [← scaleRoots_mul,mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hz),scaleRoots_one] at he
  exact he

lemma quinticDivides {F K : Type} [Field F] [Field K] [Algebra F K]
    (e : F ≃+* ZMod 19) (hv : (f19 (X : K[X])).Splits) : 5 ∣ Module.finrank F K := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let q : F[X] := f19 X
  have hm : q.Monic := by unfold q f19; monicity!
  have hd : q.natDegree = 5 := by unfold q f19; compute_degree!
  have hi : Irreducible q := liftMonic e.toRingHom hm (by
    rw [show q = f19 X from rfl, f19_map]
    exact quintic_irred)
  have hs : (q.map (algebraMap F K)).Splits := by
    rw [show q = f19 X from rfl, f19_map]
    exact hv
  obtain ⟨x,hx⟩ := hs.exists_eval_eq_zero (ne_of_gt (by
    rw [← natDegree_pos_iff_degree_pos,hm.natDegree_map,hd]; decide))
  rw [eval_map_algebraMap] at hx
  have he := minpoly.eq_of_irreducible_of_monic hi hx hm
  have hf : Module.finrank F F⟮x⟯ = 5 := by
    rw [IntermediateField.adjoin.finrank (show IsIntegral F x from ⟨q,hm,hx⟩),← he,hd]
  rw [← Module.finrank_mul_finrank F F⟮x⟯ K,hf]
  exact dvd_mul_right _ _

namespace Certificate
variable {f : ℤ[X]} (h : Certificate f)
include h

theorem residue (F K : Type) [Field F] [Field K] [Algebra F K]
    (e : F ≃+* ZMod 19) (hv : (f.integralNormalization.map (algebraMap ℤ K)).Splits) :
    5 ∣ Module.finrank F K := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let w := (algebraMap F K).comp e.symm.toRingHom
  let v := algebraMap ℤ (ZMod 19)
  let u := algebraMap ℤ K
  have eq : u = w.comp v := Subsingleton.elim _ _
  have hl : u f.leadingCoeff ≠ 0 := by
    rw [eq]
    exact (map_ne_zero_iff w w.injective).mpr h.leading19
  have hmap : f.map u = octic X := by
    rw [eq,← Polynomial.map_map,show f.map v = octic X from h.nineteen, octic_map]
  have hz : f.map u ≠ 0 := by
    have hd := (natDegree_map_eq_iff.mpr (Or.inl hl))
    intro he
    rw [he,natDegree_zero,h.deg] at hd
    contradiction
  have hs : (f.map u).Splits := unscale hz (by rw [integralNormalization_map _ _ hl]; exact hv)
  have hp : (19:K[X]) = 0 := by
    have ht := congrArg ((C : K →+* K[X]).comp w) (show (19:ZMod 19) = 0 by decide)
    simpa [map_ofNat] using ht
  apply quinticDivides e
  apply hs.of_dvd hz
  rw [hmap,identity19 hp]
  exact dvd_mul_left _ _

end Certificate
end Steiner.Arithmetic
