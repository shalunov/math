module
public import Steiner.Factors

@[expose] public section

noncomputable section
namespace Steiner.Arithmetic
open Polynomial Elim IntermediateField

/-- The only input to the obstruction: an integer polynomial of degree at
most eight with the specified reductions. Higher coefficients are excluded,
so that reductions really do preserve the leading term. -/
structure Certificate (f : ℤ[X]) : Prop where
  small : f.natDegree ≤ 8
  eleven : f.map (algebraMap ℤ (ZMod 11)) = octic X
  nineteen : f.map (algebraMap ℤ (ZMod 19)) = octic X

lemma octic_naturality {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) :
    φ (octic x) = octic (φ x) := by simp [octic,map_ofNat]

lemma octic_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (octic X).map φ = octic X := by
  change (mapRingHom φ) (octic X) = octic X
  rw [octic_naturality]; simp

lemma oct11_degree : (octic (X : (ZMod 11)[X])).natDegree = 8 := by
  unfold octic
  compute_degree!

lemma oct19_degree : (octic (X : (ZMod 19)[X])).natDegree = 8 := by
  unfold octic
  compute_degree!

def examplePoly : ℤ[X] := octic X

theorem exampleCertificate : Certificate examplePoly := by
  refine ⟨?_,octic_map _,octic_map _⟩
  unfold examplePoly octic
  compute_degree!

namespace Certificate
variable {f : ℤ[X]} (h : Certificate f)
include h

lemma deg : f.natDegree = 8 := by
  apply h.small.antisymm
  have hs := natDegree_map_le (p:=f) (f:=algebraMap ℤ (ZMod 11))
  rw [h.eleven,oct11_degree] at hs
  exact hs

lemma nonzero : f ≠ 0 := fun he => by have hd := h.deg; rw [he,natDegree_zero] at hd; contradiction

lemma leading11 : algebraMap ℤ (ZMod 11) f.leadingCoeff ≠ 0 := by
  apply Or.resolve_right _ (show f.natDegree ≠ 0 by rw [h.deg]; decide)
  exact natDegree_map_eq_iff.mp (by rw [h.deg,h.eleven,oct11_degree])

lemma leading19 : algebraMap ℤ (ZMod 19) f.leadingCoeff ≠ 0 := by
  apply Or.resolve_right _ (show f.natDegree ≠ 0 by rw [h.deg]; decide)
  exact natDegree_map_eq_iff.mp (by rw [h.deg,h.nineteen,oct19_degree])

theorem irred : Irreducible (f.integralNormalization.map (algebraMap ℤ ℚ)) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hm := monic_integralNormalization h.nonzero
  apply hm.irreducible_iff_irreducible_map_fraction_map.mp
  apply liftMonic (algebraMap ℤ (ZMod 11)) hm
  let v := algebraMap ℤ (ZMod 11)
  have hd : (f.integralNormalization.map v).natDegree = 8 := by
    rw [hm.natDegree_map,natDegree_integralNormalization,h.deg]
  apply smallFields (hm.map v) (by rw [hd]; decide)
  intro K _ _ _ m hm' hm'' hc x hx
  rw [hd] at hm''
  let w := algebraMap (ZMod 11) K
  let t := w.comp v
  have hl : t f.leadingCoeff ≠ 0 := (map_ne_zero_iff w w.injective).mpr h.leading11
  have hs : eval₂ t x f.integralNormalization = 0 := by
    rw [← eval_map, show t = w.comp v from rfl, ← Polynomial.map_map]
    exact (eval_map_algebraMap _ _).trans hx
  let y := x / (t f.leadingCoeff)
  have hxy : t f.leadingCoeff * y = x := mul_div_cancel₀ x hl
  rw [← hxy, integralNormalization_eval₂_leadingCoeff_mul (by rw [h.deg]; decide)] at hs
  have hz := (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ hl)
  apply noOcticRoot K m hm' hm'' hc y
  rw [← eval_map, show t = w.comp v from rfl, ← Polynomial.map_map,
    show f.map v = octic X from h.eleven,octic_map] at hz
  exact (show eval y (octic X) = octic y by
    change evalRingHom y (octic X) = octic y
    rw [octic_naturality]; simp).symm.trans hz

end Certificate
end Steiner.Arithmetic
