import PTStamp

/-! Equal ranks cost at most one whole fine cell per occupied pair of turns.
This charge is assessed on the original pairs, before any coloring. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthTwo
open Rule Spacer Replacement Feldman Finset DepthOne
open scoped Classical

variable {m T U n d B : ℕ} {a b : Fin n} {z z' : Bool}
variable (X : Track m T) (Y : Track m U)

theorem turn_floor (hb : 0 < B) (hd : 0 < d) {i j : Fin m}
    (he : X.bin (Nat.mul_pos hb hd) i = X.bin (Nat.mul_pos hb hd) j) :
    X.x i / B / d = X.x j / B / d := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      ← X.unbin (Nat.mul_pos hb hd), ← X.unbin (Nat.mul_pos hb hd) j,he]

theorem collision_mass (hb : 0 < B) (hd : 0 < d) (hh : a ≠ b ∨ z ≠ z')
    (S : Finset (Fin m))
    (he : ∀ i ∈ S, stamp hd a z (X.x i / B) = stamp hd b z' (Y.x i / B)) :
    S.card ≤ B * (T / (B*d) + U / (B*d) + 3) := by
  let hp := Nat.mul_pos hb hd
  let G := X.grid Y hp
  have unique (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hij : i ≤ j) (hc : G.cell i = G.cell j) :
      X.bin hb i = X.bin hb j := by
    have hx := turn_floor X hb hd (i := i) (j := j) (congrArg (fun c : G.Used => c.val.1) hc)
    have hy := turn_floor Y hb hd (i := i) (j := j) (congrArg (fun c : G.Used => c.val.2) hc)
    have eq := collision_unique hd hh (he i hi) (he j hj)
      (Nat.div_le_div_right (X.inc.monotone hij)) (Nat.div_le_div_right (Y.inc.monotone hij)) hx hy
    exact Fin.ext (congrArg (· - X.base / B) eq.1)
  have cap (c : G.Used) : (S.filter (fun i => G.cell i = c)).card ≤ B := by
    rcases (S.filter (fun i => G.cell i = c)).eq_empty_or_nonempty with h|⟨j,hj⟩
    · rw [h,card_empty]; exact Nat.zero_le _
    apply X.bin_capacity hb _ (X.bin hb j)
    intro i hi
    obtain ⟨him,hic⟩ := mem_filter.mp hi
    obtain ⟨hjm,hjc⟩ := mem_filter.mp hj
    rcases le_total i j with h|h
    · exact unique i him j hjm h (hic.trans hjc.symm)
    exact (unique j hjm i him h (hjc.trans hic.symm)).symm
  have count : Fintype.card G.Used ≤ T/(B*d) + U/(B*d) + 3 := by
    refine G.count.trans ?_
    change T/(B*d) + 2 + (U/(B*d) + 2) - 1 ≤ _
    have := Nat.zero_le (T/(B*d))
    have := Nat.zero_le (U/(B*d))
    omega
  have hs := sum_le_sum (s := univ) (fun c _ => cap c)
  rw [sum_card_fiberwise_eq_card_filter,sum_const,card_univ,smul_eq_mul,Nat.mul_comm (Fintype.card G.Used) B] at hs
  simp only [mem_univ,filter_true] at hs
  exact hs.trans (Nat.mul_le_mul_left _ count)
end ToralAbC.Symbolic.DepthTwo
