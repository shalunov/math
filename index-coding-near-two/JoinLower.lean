module

public import Foreign
public import Mathlib.Algebra.Order.Floor.Ring

/-! The join of the two incidence graphs. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace Index
open Module
open scoped Classical
variable {F H K X E : Type*} [Field F] [Field H]
    [Field K] [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E] {d m n L b c : ℕ}

abbrev packets (K : Type*) (b : ℕ) := Fin b → K
abbrev Component (F : Type*) [Field F] (d n : ℕ) := Node F (packets F n) d
abbrev PairGraph (F H : Type*) [Field F] [Field H] (d m : ℕ) :=
  Component F d (2*(d+m)) ⊕ Component H d (2*(d+m))

def component (F : Type*) [Field F] (d n : ℕ) : Graph (Component F d n) :=
  incidence F (packets F n) d

def paired (F H : Type*) [Field F] [Field H] (d m : ℕ) : Graph (PairGraph F H d m) :=
  (component F d (2*(d+m))).join (component H d (2*(d+m)))

def tests (d : ℕ) := ⌈324*(d:ℝ)*Real.log (24*d)⌉₊

lemma tests_pos (hd : 0 < d) : 0 < tests d := by
  unfold tests
  have hh : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  apply Nat.ceil_pos.mpr
  exact mul_pos (by positivity) (Real.log_pos (by linarith))

def Size (F : Type*) [Fintype F] (d : ℕ) := 8*d ≤ Fintype.card F ∧ Fintype.card F ≤ 24*d

variable [Fintype F] [Fintype H] [CharP F 2] [CharP H 3]

theorem join_blocks_lower [FiniteDimensional K X] [FiniteDimensional K E]
    (hd : 0 < d) (hm : m ≤ d) (hf : Size F d) (hh : Size H d)
    (u : Blocks (paired F H d m) K X E) :
    (m:ℝ)*(finrank K X:ℝ) ≤ 36 * Real.sqrt (tests d) * ((finrank K E:ℝ)-finrank K X) := by
  by_cases h : ((2:ℕ):K) ≠ 0
  · exact all_foreign (.inl rfl) h hd hm (by simp [packets]) hf.1 hf.2
      (tests_pos hd) (Nat.le_ceil _) u.leftSide
  · have hh' : ((3:ℕ):K) ≠ 0 := by
      replace h := not_not.mp h
      rw [show (3:ℕ) = 2+1 by rfl,Nat.cast_add,h,zero_add,Nat.cast_one]
      exact one_ne_zero
    exact all_foreign (.inr rfl) hh' hd hm (by simp [packets]) hh.1 hh.2
      (tests_pos hd) (Nat.le_ceil _) u.rightSide

theorem join_linear_lower (hd : 0 < d) (hm : m ≤ d) (hf : Size F d) (hh : Size H d)
    (C : (PairGraph F H d m → packets K b) →ₗ[K] packets K c) (hC : Valid (paired F H d m) C) :
    (m:ℝ)*b ≤ 36 * Real.sqrt (tests d) * ((c:ℝ)-b) := by
  obtain ⟨u⟩ := linear_blocks _ C hC
  simpa only [packets,Module.finrank_pi,Fintype.card_fin] using join_blocks_lower hd hm hf hh u

theorem join_rate_lower (hd : 0 < d) (hm : m ≤ d) (hf : Size F d) (hh : Size H d)
    (hb : 0 < b) (C : (PairGraph F H d m → packets K b) →ₗ[K] packets K c)
    (hC : Valid (paired F H d m) C) :
    1 + (m:ℝ) / (36 * Real.sqrt (tests d)) ≤ (c:ℝ)/b := by
  have hv := join_linear_lower hd hm hf hh C hC
  have h₁ : 0 < (b:ℝ) := by positivity
  have h₂ : 0 < 36 * Real.sqrt (tests d) := by have := tests_pos hd; positivity
  rw [le_div_iff₀ h₁,add_mul,one_mul,div_mul_eq_mul_div,←le_sub_iff_add_le',div_le_iff₀ h₂]
  linarith

end Index

#print axioms Index.join_rate_lower
