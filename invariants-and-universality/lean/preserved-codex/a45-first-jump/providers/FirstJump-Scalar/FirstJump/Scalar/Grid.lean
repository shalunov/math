import FirstJump.Scalar.Polynomial

open Set
namespace FirstJump.Scalar
noncomputable section

/-- Numerator of the polynomial on a grid of denominator D, with denominator 8D⁴. -/
def numerator (D s t b : ℕ) := 8*b*D*D*D + b*(D-b)*(s*D+b*t)
def scaled (D m : ℕ) := 8*m*D*D*D

theorem numerator_exact {D s t b : ℕ} (hD : 0 < D) (hb : b ≤ D) :
    poly (s / (D:ℝ)) (t / D) (b / D) = (numerator D s t b:ℝ)/(8*D^4) := by
  unfold poly ε g numerator
  push_cast [Nat.cast_sub hb]
  field_simp

theorem scaled_exact {D m : ℕ} (hD : 0 < D) :
    (m:ℝ)/D = (scaled D m:ℝ)/(8*D^4) := by
  unfold scaled
  push_cast
  field_simp

theorem poly_le_poly {s s' t t' b b' : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hb' : b' ∈ Icc (0:ℝ) 1)
    (es : s ≤ s') (et : t ≤ t') (eb : b ≤ b') :
    poly s t b ≤ poly s' t' b' := by
  refine ((poly_strictMonoOn hs ht).monotoneOn hb hb' eb).trans ?_
  have k : 0 ≤ ε * g b' :=
    mul_nonneg (by norm_num [ε]) (mul_nonneg hb'.1 (sub_nonneg.mpr hb'.2))
  have q := hb'.1
  unfold poly
  gcongr

end
end FirstJump.Scalar
