module
public import IUGroupEventual

/-! # A common exponent from residual finiteness of every member -/

@[expose] public section

namespace IU.Root.Ch17.JointGroups.Boundary

universe u

/-- Without a common exponent, choose a nonidentity `i!`-th power in a
model for each `i`. Modulo eventual equality, this sequence is a nonidentity
element with a root of every positive order. No finite quotient detects it. -/
theorem common_exponent {E : Set (GroupWord × GroupWord)} (h : AllRF.{u} E) :
    ∃ e : ℕ, 0 < e ∧ ∀ (G : Type u) [Group G], GroupModels E G → ∀ x : G, x ^ e = 1 := by
  by_contra! hbad
  choose G inst hm x hx using fun i => hbad i.factorial (Nat.factorial_pos i)
  let y (i : ℕ) := x i ^ i.factorial
  obtain ⟨Q, _, _, f, hne, heq⟩ := exists_eventual_sep h hm y hx
  let z (i : ℕ) := x i ^ (i.factorial / Nat.card Q)
  have hz : f y = f (z ^ Nat.card Q) := by
    apply heq
    filter_upwards [Filter.eventually_ge_atTop (Nat.card Q)] with i hi
    simp only [y, z, Pi.pow_apply, ← pow_mul, Nat.div_mul_cancel (Nat.dvd_factorial Nat.card_pos hi)]
  exact hne (hz.trans ((map_pow f z _).trans pow_card_eq_one'))

end IU.Root.Ch17.JointGroups.Boundary
