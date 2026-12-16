module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! One binary syndrome resolves all distinct data words on a small
list, even with an arbitrary additive mask carried by the sacrificed
check pairs. No distributional assumption enters this counting lemma. -/
open Matrix Finset
noncomputable section
namespace Marginal.Hash
abbrev B := ZMod 2
abbrev Word (D : Type) := D → B
abbrev Rows (S D : Type) := Matrix S D B
variable {D S X : Type} [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]

lemma bit_one : ∀ x : B, x ≠ 0 → x = 1 := by decide
lemma bit_double : ∀ x : B, x+x = 0 := by decide
lemma word_double (x : Word D) : x+x=0 := by funext i; exact bit_double (x i)

def column (i : D) (b : Word S) : Rows S D := Matrix.of fun s j => if i=j then b s else 0

lemma spike {x : Word D} {i : D} (hi : x i ≠ 0) (b : Word S) :
    (column i b) *ᵥ x = b := by
  funext s
  simp [Matrix.mulVec,dotProduct,column,ite_mul,bit_one _ hi]

lemma balanced {x : Word D} (hx : x ≠ 0) (t : Word S) :
    Fintype.card (Word S) * (∑ F : Rows S D, if F *ᵥ x = t then 1 else 0) =
    Fintype.card (Rows S D) := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h; exact hx (funext h)
  have shift (b : Word S) : (∑ F : Rows S D, if F *ᵥ x + b = t then (1:ℕ) else 0) =
            ∑ F : Rows S D, if F *ᵥ x = t then 1 else 0 := by
    refine Fintype.sum_equiv (Equiv.addRight (column i b)) _ _ ?_
    intro F
    change _ = if (F+column i b) *ᵥ x = t then (1:ℕ) else 0
    rw [Matrix.add_mulVec,spike hi]
  calc
    _ = ∑ _b : Word S, ∑ F : Rows S D, if F *ᵥ x = t then 1 else 0 := by simp
    _ = ∑ b : Word S, ∑ F : Rows S D, if F *ᵥ x + b = t then 1 else 0 := by simp_rw [shift]
    _ = ∑ _F : Rows S D, (1:ℕ) := by
      rw [sum_comm]
      apply sum_congr rfl; intro F _
      simp [← eq_sub_iff_add_eq']
    _ = _ := by simp

def bad (u : X → Word D) (v : X → Word S) (F : Rows S D) (x y : X) : ℕ :=
  if u x ≠ u y ∧ F *ᵥ (u x-u y) = v y - v x then 1 else 0

lemma few_bad (u : X → Word D) (v : X → Word S) (G : Finset X) :
    Fintype.card (Word S) * (∑ F : Rows S D, ∑ x ∈ G, ∑ y ∈ G, bad u v F x y) ≤
      G.card^2 * Fintype.card (Rows S D) := by
  calc
    _ = ∑ x ∈ G, ∑ y ∈ G,
          Fintype.card (Word S) * (∑ F : Rows S D, bad u v F x y) := by
      rw [sum_comm]
      simp only [mul_sum]
      apply sum_congr rfl; intro x _
      rw [sum_comm]
    _ ≤ ∑ _x ∈ G, ∑ _y ∈ G, Fintype.card (Rows S D) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases h : u x = u y
      · simp [bad,h]
      · simp only [bad,ne_eq,h,not_false_eq_true,true_and]
        exact (balanced (sub_ne_zero.mpr h) (v y-v x)).le
    _ = _ := by simp [pow_two,mul_assoc]

def readout (F : Rows S D) (msg : Word D) (mask : Word S) := F *ᵥ msg + mask

theorem resolving (u : X → Word D) (v : X → Word S) (G : Finset X)
    (h : G.card^2 < 2 ^ Fintype.card S) :
    ∃ F : Rows S D, ∀ x ∈ G, ∀ y ∈ G,
      readout F (u x) (v x) = readout F (u y) (v y) → u x = u y := by
  by_contra! he
  have each (F : Rows S D) : 1 ≤ ∑ x ∈ G, ∑ y ∈ G, bad u v F x y := by
    obtain ⟨x,hx,y,hy,eq,ne⟩ := he F
    have d : F *ᵥ (u x-u y) = v y-v x := by
      rw [Matrix.mulVec_sub,sub_eq_sub_iff_add_eq_add,add_comm (v y)]
      exact eq
    have z : bad u v F x y = 1 := if_pos ⟨ne,d⟩
    calc
      1 = bad u v F x y := z.symm
      _ ≤ ∑ t ∈ G, bad u v F x t := single_le_sum (fun _ _ => Nat.zero_le _) hy
      _ ≤ _ := single_le_sum (f:=fun z => ∑ y ∈ G, bad u v F z y) (fun _ _ => Nat.zero_le _) hx
  have k := sum_le_sum (s:=univ) fun F _ => each F
  have t := (Nat.mul_le_mul_left (Fintype.card (Word S)) k).trans (few_bad u v G)
  have c : Fintype.card (Word S) = 2 ^ Fintype.card S := by
    simp [Word,B,Fintype.card_fun,ZMod.card]
  rw [c] at t
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at t
  exact (Nat.not_lt_of_ge t) (Nat.mul_lt_mul_of_pos_right h Fintype.card_pos)

#print axioms resolving
end Marginal.Hash
end
