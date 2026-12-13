module

public import Minkowski50.Radial
public import Minkowski50.Period

@[expose] public section

open Matrix Real
namespace Inhomogeneous

theorem hermite_unimodular {n : ℕ} (hn : 0 < n) {A : Mat n} (hA : |A.det| = 1) :
    Cert.HermiteBound n (short A) := by
  have hc := short_nonneg A
  rcases hc.eq_or_lt with he|hp
  · unfold Cert.HermiteBound
    simp only [← he,zero_mul,zero_div,zero_pow hn.ne']
    exact sq_nonneg _
  have h := lattice_pack hA hp
  rw [cap_integral hn hp.le] at h
  have hg : 0 < Gamma ((n:ℝ)/2+2) := Gamma_pos_of_pos (by positivity)
  have hb := (div_le_one hg).mp ((mul_le_iff_le_one_right hp).mp h)
  have hs := (sq_le_sq₀ (by positivity) hg.le).mpr hb
  rw [← pow_mul, Nat.mul_comm, pow_mul, mul_pow, sq_sqrt (by positivity), sq_sqrt pi_pos.le,
    show short A/2 * π = short A*π/2 by ring] at hs
  exact hs

lemma dual_det {n : ℕ} {A : Mat n} (hA : |A.det| = 1) : |(dual A).det| = 1 := by
  simp [dual, det_nonsing_inv, Ring.inverse_eq_inv, abs_inv,hA]

theorem hermite50 : Cert.Hermite stableCases := by
  rintro d hd _ c u e ⟨A,hA,rfl,_,_⟩
  exact hermite_unimodular (by omega) (dual_det hA.1)

end Inhomogeneous
