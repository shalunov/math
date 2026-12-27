import Lean

namespace ToralAbC.Nested.Descent.Shift.Paired.Native

/-- Flat index in the complete, equal-sized parent-row cell decomposition. -/
def tick (B C L Q m d z k r : Nat) : Nat :=
  ((((m * B + d) * C + z) * L + k) * Q + r)

theorem tick_succ_stripe (B C L Q m d z k r : Nat) :
    tick B C L Q m (d+1) z k r =
      tick B C L Q m d z k r + C * L * Q := by
  simp only [tick, Nat.succ_mul, Nat.add_mul]
  ac_rfl

theorem digit_bound {a A r B : Nat} (ha : a < A) (hr : r < B) :
    a * B + r < A * B := by
  have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at h
  omega

theorem digit_eq {a r b s B : Nat} (hr : r < B) (hs : s < B)
    (h : a * B + r = b * B + s) : a = b ∧ r = s := by
  have hab : a = b := by
    apply Nat.le_antisymm
    · by_cases hh : a ≤ b
      · exact hh
      · have ht := digit_bound (Nat.lt_of_not_ge hh) hs
        omega
    · by_cases hh : b ≤ a
      · exact hh
      · have ht := digit_bound (Nat.lt_of_not_ge hh) hr
        omega
  subst b
  exact ⟨rfl, by omega⟩

theorem tick_bound {B C L Q M m d z k r : Nat} (hm : m < M) (hd : d < B)
    (hz : z < C) (hk : k < L) (hr : r < Q) :
    tick B C L Q m d z k r < M * B * C * L * Q :=
  digit_bound (digit_bound (digit_bound (digit_bound hm hd) hz) hk) hr

theorem tick_eq {B C L Q m d z k r m' d' z' k' r' : Nat}
    (hd : d < B) (hd' : d' < B) (hz : z < C) (hz' : z' < C)
    (hk : k < L) (hk' : k' < L) (hr : r < Q) (hr' : r' < Q)
    (h : tick B C L Q m d z k r = tick B C L Q m' d' z' k' r') :
    m = m' ∧ d = d' ∧ z = z' ∧ k = k' ∧ r = r' := by
  obtain ⟨h₁,e₄⟩ := digit_eq hr hr' h
  obtain ⟨h₂,e₃⟩ := digit_eq hk hk' h₁
  obtain ⟨h₃,e₂⟩ := digit_eq hz hz' h₂
  obtain ⟨e₀,e₁⟩ := digit_eq hd hd' h₃
  exact ⟨e₀,e₁,e₂,e₃,e₄⟩

/-- Both sites lie in the same parent row: an even stripe has a successor. -/
theorem even_successor_bound {H Q h i : Nat} (hh : h < H) (hi : i < Q) :
    2 * (h * Q + i) + 1 < 2 * (H * Q) := by
  have h := digit_bound hh hi
  omega

/-- The original parent width is at most eight times the count of protected
interior ticks chosen from all even stripes. -/
theorem one_eighth (H C Q L : Nat) (hL : 6 ≤ L) :
    Q * (2 * (H * Q)) * C * L * Q ≤
      8 * (Q * (H * Q) * C * (L-4) * Q) := by
  have h : 2 * L ≤ 8 * (L - 4) := by omega
  have h' := Nat.mul_le_mul_right (Q * (H * Q) * C * Q) h
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h'

/-- A window of radius one old row is inside the repeated old-word block.
The shift past the prefix alone determines the cyclic old-word phase. -/
theorem inside_repeat {L k q r s : Nat} (hk : 2 ≤ k) (hk' : k + 3 ≤ L)
    (hr : r < q) (hs : s < q) {t : Int} (ht : -(q : Int) ≤ t) (ht' : t ≤ q) :
    0 ≤ (k : Int) * q + r + t - (q - (s : Int)) ∧
    (k : Int) * q + r + t - (q - (s : Int)) < ((L : Int)-1) * q := by
  have hq : (0 : Int) ≤ q := Int.natCast_nonneg q
  have hb : (2 : Int) ≤ k := by exact_mod_cast hk
  have hu : (k : Int) + 3 ≤ L := by exact_mod_cast hk'
  have hkr : (2 : Int) * q ≤ (k : Int) * q := Int.mul_le_mul_of_nonneg_right hb hq
  have hkr' : ((k : Int) + 3) * q ≤ (L : Int) * q := Int.mul_le_mul_of_nonneg_right hu hq
  rw [Int.add_mul] at hkr'
  rw [Int.sub_mul, Int.one_mul]
  omega

theorem repeat_phase (k q r s t : Int) :
    (k*q+r+t-(q-s)) % q = (r+s+t) % q := by
  have e : k*q+r+t-(q-s) = r+s+t+(k-1)*q := by
    rw [Int.sub_mul, Int.one_mul]
    omega
  rw [e, Int.add_mul_emod_self_right]

#print axioms repeat_phase
#print axioms tick_succ_stripe
#print axioms tick_eq
#print axioms one_eighth
#print axioms inside_repeat
end ToralAbC.Nested.Descent.Shift.Paired.Native
