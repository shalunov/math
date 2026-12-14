module
public import Steiner.RawDensity
public import Steiner.FullGroup

@[expose] public section

noncomputable section
namespace Steiner.Arithmetic.Certificate
open Polynomial

/-- Irreducibility of the unscaled octic: any small factor would survive
the nonzero change of variable used for integral normalization. -/
lemma originalIrred {f : ℤ[X]} (h : Certificate f) :
    Irreducible (f.map (algebraMap ℤ ℚ)) := by
  let p := f.map (algebraMap ℤ ℚ)
  have hl : algebraMap ℤ ℚ f.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr h.nonzero
  have hi : Irreducible p.integralNormalization := by
    rw [show p = f.map (algebraMap ℤ ℚ) from rfl,integralNormalization_map _ _ hl]
    exact h.irred
  have hd : p.natDegree = 8 := (natDegree_map_eq_iff.mpr (Or.inl hl)).trans h.deg
  have hn : p ≠ 0 := by intro e; rw [e,natDegree_zero] at hd; contradiction
  apply (irreducible_iff_lt_natDegree_lt hn (not_isUnit_of_natDegree_pos p (by rw [hd]; decide))).mpr
  intro q hq hdeg hv
  apply (irreducible_iff_lt_natDegree_lt hi.ne_zero hi.not_isUnit).mp hi
    (q.scaleRoots p.leadingCoeff) ((monic_scaleRoots_iff _).mpr hq)
    (by rw [natDegree_scaleRoots,natDegree_integralNormalization]; exact hdeg)
  have hu : IsUnit (C p.leadingCoeff) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn))
  rw [← hu.dvd_mul_right,integralNormalization_mul_C_leadingCoeff]
  exact scaleRoots_dvd _ _ hv

end Steiner.Arithmetic.Certificate

namespace Steiner.Disphenoid
open Polynomial Elim

theorem octic_irreducible : Irreducible (octic (X : ℚ[X])) := by
  have h := Arithmetic.exampleCertificate.originalIrred
  unfold Arithmetic.examplePoly at h
  rw [Arithmetic.octic_map] at h
  exact h

end Steiner.Disphenoid

end
