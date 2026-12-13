module

public import Minkowski50.Criterion

@[expose] public section

namespace Inhomogeneous.Cert
open Real

/-- Combining the Sobolev pairing with the oscillatory bound. -/
def Oscillatory (d m : ℕ) (Z z c u : ℝ) : Prop :=
  12*d*z < d-u →
  ∃ v : ℝ, 0 ≤ v ∧
    π^2*c*((d:ℝ)-u-12*d*z)^2 ≤ 12*((d:ℝ)-u)*v ∧
    wave m (ratio π m z c)*v^2 ≤ (Z*(oddProd m:ℝ)^2)^2

lemma cross_barrier {d m : ℕ} {Z z c u δ : ℝ} (hc : 0 < c) (hz : 0 ≤ z)
    (hδ : 12*(d:ℝ)*z < d-δ)
    (h : crossing π d m Z z c δ) (hs : Oscillatory d m Z z c u) :
    δ ≤ u := by
  by_contra! hu
  let p := 12*(d:ℝ)*z
  let x := (d:ℝ)-u
  let b := (d:ℝ)-δ
  let w := wave m (ratio π m z c)
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p < b := hδ
  have hb := hp.trans_lt hp'
  have hxb : b < x := by unfold b x; linarith
  have hx := hb.trans hxb
  have hw : 0 < w := by
    have hR : 0 < ratio π m z c := (Nat.cast_nonneg _).trans_lt h.1
    exact mul_pos (pow_pos hR _) (sub_pos.mpr h.1)
  obtain ⟨v,hv,hpair,hwave⟩ := hs (hp'.trans hxb)
  have hk : x*(b-p)^2 < b*(x-p)^2 := by
    have hbp : p^2 < b*x := by
      nlinarith [mul_lt_mul_of_pos_left hp' hb, mul_nonneg hp (sub_nonneg.mpr hp'.le),
        mul_lt_mul_of_pos_left hxb hb]
    nlinarith only [mul_pos (sub_pos.mpr hxb) (sub_pos.mpr hbp)]
  have ht : π^2*c*(b-p)^2 < 12*b*v := by
    apply (mul_lt_mul_iff_right₀ hx).mp
    calc
      x * (π^2*c*(b-p)^2) = π^2*c*(x*(b-p)^2) := by ring
      _ < π^2*c*(b*(x-p)^2) := mul_lt_mul_of_pos_left hk (by positivity)
      _ = b * (π^2*c*(x-p)^2) := by ring
      _ ≤ b*(12*x*v) := mul_le_mul_of_nonneg_left hpair hb.le
      _ = x*(12*b*v) := by ring
  have hsq := (sq_lt_sq₀ (by positivity : 0 ≤ π^2*c*(b-p)^2) (by positivity)).mpr ht
  have hlt := mul_lt_mul_of_pos_left hsq hw
  have hcontr : w * (π^2*c*(b-p)^2)^2 < (12*b*Z*(oddProd m:ℝ)^2)^2 := by
    calc
      _ < w * (12*b*v)^2 := hlt
      _ = (12*b)^2 * (w*v^2) := by ring
      _ ≤ (12*b)^2 * (Z*(oddProd m:ℝ)^2)^2 :=
        mul_le_mul_of_nonneg_left hwave (sq_nonneg _)
      _ = _ := by ring
  exact hcontr.not_ge h.2

end Inhomogeneous.Cert
