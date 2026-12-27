import DATrack

/-! Convert the integer pair estimate to the normalized distance,
then use the two separate length guards for the numerical specialization. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Spacer Replacement Feldman Finset
open scoped Classical

def lower (s B L l H : ℕ) : ℝ :=
  1 - 4 / (s : ℝ) - (16 + 6 * (B : ℝ)) * L / (s * (H : ℝ)) - 2 / (l : ℝ) - 8 / (H : ℝ)

variable {s B L l T U m D : ℕ}

theorem normalize (hs : 0 < s) (hl : 0 < l) (hh : 0 < T + U)
    (h : s * m ≤ 2 * (T+U) + (8 + 3 * B) * L + s * (T/l + U/l + 4)) :
    lower s B L l (T+U) ≤ 1 - 2 * (m : ℝ) / ↑(T+U) := by
  let H := T+U
  let d := T/l + U/l
  have hδ : d*l ≤ H := by
    unfold d H
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
  have h₁ : (d : ℝ) * l ≤ (H : ℝ) := by exact_mod_cast hδ
  have h₂ : (s : ℝ) * m ≤ 2 * (H : ℝ) + (8 + 3 * (B : ℝ)) * L +
      s * ((d : ℝ) + 4) := by exact_mod_cast h
  have hn : 0 < H := hh
  change lower s B L l H ≤ 1 - 2 * (m : ℝ) / H
  unfold lower
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (l : ℝ) by positivity),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (s : ℝ) by positivity)]

theorem guards (hD : 4 ≤ D) (hB : 256 ≤ B) (hL : 0 < L)
    (hT : D * B * L ≤ T * 16) (hU : D * B * L ≤ U * 16) :
    128 ≤ T+U ∧ (16 + 6 * B) * L ≤ 14 * (T+U) := by
  have h : B * L ≤ 2 * (T+U) := by
    have hd := Nat.mul_le_mul_right (B*L) hD
    rw [← Nat.mul_assoc D] at hd
    omega
  have hb := Nat.le_mul_of_pos_right B hL
  have hc := Nat.mul_le_mul_right L (show 16 + 6 * B ≤ 7 * B by omega)
  rw [Nat.mul_assoc 7] at hc
  omega

theorem numeric {H : ℕ} (hs : 256 ≤ s) (hl : 11 ≤ l)
    (hh : 128 ≤ H) (hc : (16 + 6 * B) * L ≤ 14 * H) :
    (1/2 : ℝ) ≤ lower s B L l H := by
  have hs' : 256 ≤ (s : ℝ) := by exact_mod_cast hs
  have hl' : 11 ≤ (l : ℝ) := by exact_mod_cast hl
  have hh' : 128 ≤ (H : ℝ) := by exact_mod_cast hh
  have hc' : (16 + 6 * (B : ℝ)) * L ≤ 14 * (H : ℝ) := by exact_mod_cast hc
  have ps : 0 < (s : ℝ) := by linarith only [hs']
  have ph : 0 < (H : ℝ) := by linarith only [hh']
  have pl : 0 < (l : ℝ) := by linarith only [hl']
  have ha : 4 / (s : ℝ) ≤ 1 / 64 := by rw [div_le_iff₀ ps]; linarith only [hs']
  have hb : (16 + 6 * (B : ℝ)) * L / (s * (H : ℝ)) ≤ 14 / 256 := by
    rw [div_le_iff₀ (mul_pos ps ph)]
    linarith only [hc', mul_le_mul_of_nonneg_right hs' ph.le]
  have hd : 2 / (l : ℝ) ≤ 2 / 11 := by rw [div_le_iff₀ pl]; linarith only [hl']
  have he : 8 / (H : ℝ) ≤ 8 / 128 := by rw [div_le_iff₀ ph]; linarith only [hh']
  unfold lower
  linarith only [ha,hb,hd,he]
end ToralAbC.Symbolic.DepthOne
