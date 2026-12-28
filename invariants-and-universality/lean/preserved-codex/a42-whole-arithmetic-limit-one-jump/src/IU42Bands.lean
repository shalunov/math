/-
Integer rounding with separated boundary strips. For a tolerated error K,
take strips of 2K+1 consecutive residues. At most one strip contains
the given residue. Outside the selected strip a change of at most K
cannot cross the corresponding rounding boundary.
-/
import IU42Game

set_option autoImplicit false
namespace IUA42.Round

def stride (K : ℕ) := 2*K+1
theorem stride_pos (K : ℕ) : 0 < stride K := Nat.zero_lt_succ _

def Band (W K i v : ℕ) : Prop :=
  i * stride K ≤ v % W ∧ v % W < i * stride K + stride K

theorem band_unique {W K v i j : ℕ} (hi : Band W K i v) (hj : Band W K j v) : i = j := by
  have haux {a b : ℕ} (ha : Band W K a v) (hb : Band W K b v) (h : a < b) : False := by
    have hm := Nat.mul_le_mul_right (stride K) (show a+1 ≤ b from h)
    rw [Nat.add_mul,one_mul] at hm
    exact (not_lt_of_ge (le_trans hm hb.1)) ha.2
  exact le_antisymm (le_of_not_gt (haux hj hi)) (le_of_not_gt (haux hi hj))

def bucket (W K i v : ℕ) : ℕ := (v + (W - (i * stride K + K))) / W

theorem bucket_near (W K i v : ℕ) (hw : 0 < W) :
    Near W v (bucket W K i v * W) := by
  let t := W - (i * stride K + K)
  have h₁ := Nat.div_mul_le_self (v+t) W
  have h₂ := Nat.lt_div_mul_add (a := v+t) hw
  have ht : t ≤ W := Nat.sub_le _ _
  exact ⟨le_trans (Nat.le_add_right v t) h₂.le,le_trans h₁ (Nat.add_le_add_left ht v)⟩

theorem bucket_formula {W K i v y : ℕ} (hw : 0 < W) (hi : i < W / stride K)
    (hg : ¬ Band W K i v) (hy : Near K v y) :
    bucket W K i y = if v % W < i * stride K then v/W else v/W+1 := by
  have hi' := (Nat.le_div_iff_mul_le (stride_pos K)).mp (show i+1 ≤ W / stride K from hi)
  rw [Nat.add_mul,one_mul] at hi'
  have hk : stride K = 2*K+1 := rfl
  have he := Nat.div_add_mod v W
  rw [mul_comm W (v/W)] at he
  have hr := Nat.mod_lt v hw
  unfold Band at hg
  unfold Near at hy
  unfold bucket
  split
  · apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul,one_mul]
      omega
  · apply Nat.div_eq_of_lt_le
    · rw [Nat.add_mul,one_mul]
      omega
    · rw [Nat.add_mul,one_mul,Nat.add_mul,one_mul]
      omega

theorem bucket_same {W K i v y : ℕ} (hw : 0 < W) (hi : i < W / stride K)
    (hg : ¬ Band W K i v) (hy : Near K v y) : bucket W K i v = bucket W K i y :=
  (bucket_formula hw hi hg (show Near K v v from ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩)).trans
    (bucket_formula hw hi hg hy).symm

theorem slots_lower {W D : ℕ} (hD : 0 < D) (h : D ≤ W) : W ≤ 2*D*(W/D) := by
  have h₁ := Nat.lt_mul_div_succ W hD
  rw [Nat.mul_add,Nat.mul_one] at h₁
  have h₂ := Nat.mul_le_mul_left D (Nat.div_pos h hD)
  rw [Nat.mul_one] at h₂
  rw [Nat.mul_assoc]
  omega

end IUA42.Round
