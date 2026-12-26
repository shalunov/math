import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Rosłanowski–Shelah, pp. 79–80, 95. The base-2 random creature is the
one-bit special case with no additional fixing. Norms and all domains are
finite. The denominator counts all completions, including those outside P. -/
open Finset
namespace IU11121.Measured
noncomputable section

def threshold (k i : ℕ) : ℝ :=
  ((2 : ℝ) ^ (2 ^ (k + 3) : ℕ) + 1) * i +
    (2 : ℝ) ^ (2*k+7) / Real.logb 2 (1 + ((2 : ℝ) ^ (2 ^ (2*k+7) : ℕ))⁻¹)

def phi (k : ℕ) : ℕ → ℕ
  | 0 => 2^(k+4)
  | i+1 => ⌈threshold k (phi k i)⌉₊ + 1

theorem growth (k i : ℕ) : threshold k (phi k i) < (phi k (i+1) : ℝ) := by
  rw [phi,Nat.cast_add,Nat.cast_one]
  exact (Nat.le_ceil _).trans_lt (lt_add_one _)

inductive Kind | star | random
  deriving DecidableEq

def width : Kind → ℕ → ℕ
  | .star,k => 2 ^ (1 + Nat.log 2 (phi k (k+1)))
  | .random,_ => 1

abbrev Word (d : Kind) (k : ℕ) := Fin (width d k) → Bool
abbrev Mask (d : Kind) (k : ℕ) := Fin (width d k) → Option Bool
variable {d : Kind} {k : ℕ}

def domain (g : Mask d k) := univ.filter (fun i => (g i).isSome)
def Extends (g h : Mask d k) := ∀ i b, g i = some b → h i = some b
def Fits (g : Mask d k) (x : Word d k) := ∀ i b, g i = some b → x i = b

def completions (g : Mask d k) := by
  classical
  exact univ.filter (Fits g)

theorem completions_mem (g : Mask d k) (x : Word d k) :
    x ∈ completions g ↔ Fits g x := by
  classical
  simp [completions]

theorem inhabited_mask (g : Mask d k) : (completions g).Nonempty := by
  refine ⟨fun i => (g i).getD false,(completions_mem _ _).mpr ?_⟩
  intro i b h
  simp [h]

structure Creature (d : Kind) (k : ℕ) where
  n : ℕ
  bound : n ≤ k
  g : Mask d k
  pos : Finset (Word d k)
  inhabited : pos.Nonempty
  fits : ∀ x ∈ pos, Fits g x
  capacity : d = .star → (domain g).card ≤ phi k (k - n)
  random : d = .random → n = k ∧ ∀ i, g i = none

def Stronger (s t : Creature d k) :=
  s.n ≤ t.n ∧ Extends t.g s.g ∧ s.pos ⊆ t.pos

theorem Stronger.refl (t : Creature d k) : Stronger t t :=
  ⟨le_rfl,fun _ _ h => h,Subset.rfl⟩

theorem Stronger.trans {s t u : Creature d k} (h : Stronger s t) (e : Stronger t u) :
    Stronger s u :=
  ⟨h.1.trans e.1,fun i b l => h.2.1 i b (e.2.1 i b l),h.2.2.trans e.2.2⟩

def Checks (t : Creature d k) (h : Mask d k) :=
  Extends t.g h ∧ (if d = .star then (domain h \ domain t.g).card ≤ 2^(k+3) else h = t.g)

def checks (t : Creature d k) := by
  classical
  exact univ.filter (Checks t)

theorem checking (t : Creature d k) : (checks t).Nonempty := by
  classical
  refine ⟨t.g,?_⟩
  simp only [checks,mem_filter,mem_univ,true_and,Checks]
  exact ⟨fun _ _ h => h,by split <;> simp⟩

def average (t : Creature d k) (r : Word d k → ℝ) (h : Mask d k) : ℝ :=
  (∑ x ∈ completions h ∩ t.pos, r x) / (completions h).card

def F (t : Creature d k) (r : Word d k → ℝ) := (checks t).inf' (checking t) (average t r)

theorem mono (t : Creature d k) {r s : Word d k → ℝ} (h : ∀ x ∈ t.pos, r x ≤ s x) :
    F t r ≤ F t s := by
  apply le_inf'
  intro g hg
  apply (inf'_le (average t r) hg).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun x hx => h x (mem_inter.mp hx).2

theorem nonnegative (t : Creature d k) {r : Word d k → ℝ} (h : ∀ x ∈ t.pos, 0 ≤ r x) :
    0 ≤ F t r := by
  apply le_inf'
  exact fun g _ => div_nonneg (sum_nonneg (fun x hx => h x (mem_inter.mp hx).2)) (Nat.cast_nonneg _)

theorem at_most_one (t : Creature d k) {r : Word d k → ℝ} (h : ∀ x ∈ t.pos, r x ≤ 1) :
    F t r ≤ 1 := by
  obtain ⟨g,hg⟩ := checking t
  apply (inf'_le (average t r) hg).trans
  have pos : (0 : ℝ) < (completions g).card :=
    Nat.cast_pos.mpr (card_pos.mpr (inhabited_mask g))
  apply (div_le_iff₀ pos).mpr
  have e := sum_le_sum (s := completions g ∩ t.pos)
    (fun x hx => h x (mem_inter.mp hx).2)
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul] at e ⊢
  exact e.trans (Nat.cast_le.mpr (card_le_card inter_subset_left))

def full (d : Kind) (k : ℕ) : Creature d k where
  n := k
  bound := le_rfl
  g := fun _ => none
  pos := univ
  inhabited := univ_nonempty
  fits := by intro x _ i b h; cases h
  capacity := by simp [domain]
  random := fun _ => ⟨rfl,fun _ => rfl⟩

theorem full_average (d : Kind) (k : ℕ) :
    F (full d k) (fun _ => 1) = 1 := by
  apply le_antisymm (at_most_one _ (fun _ _ => le_rfl))
  apply le_inf'
  intro g _
  have n : (0 : ℝ) < (completions g).card :=
    Nat.cast_pos.mpr (card_pos.mpr (inhabited_mask g))
  simp [average,full,div_self n.ne']

end
end IU11121.Measured
