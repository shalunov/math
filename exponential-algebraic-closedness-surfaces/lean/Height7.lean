module
public import Propagation
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP
variable {n d : ℕ} {J : Type}

/-- Sublevel set of the degree-one height, written via a primitive linear equation.
The leading coefficient is nonzero since the equation has a root. -/
def heightOne (y H : ℝ) :=
  ∃ a b : ℤ, IsCoprime a b ∧ a ≠ 0 ∧ (a:ℝ)*y + b = 0 ∧ |(a:ℝ)| ≤ H ∧ |(b:ℝ)| ≤ H

theorem integer_height (z : ℤ) (H : ℝ) :
    heightOne (z:ℝ) H ↔ 1 ≤ H ∧ |(z:ℝ)| ≤ H := by
  constructor
  · rintro ⟨a,b,_,ha,he,h1,h2⟩
    have hh : 1 ≤ |(a:ℝ)| := by
      have : 1 ≤ |a| := by have ho := abs_pos.mpr ha; omega
      exact_mod_cast this
    refine ⟨hh.trans h1,?_⟩
    calc
      _ ≤ |(a:ℝ)| * |(z:ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hh
      _ = |(b:ℝ)| := by rw [← abs_mul,eq_neg_of_add_eq_zero_left he,abs_neg]
      _ ≤ _ := h2
  · rintro ⟨h1,h2⟩
    exact ⟨1,-z,⟨1,0,by ring⟩,one_ne_zero,by simp,by simpa using h1,by simpa using h2⟩

theorem height_witness (R : Space n → Output J → Prop) {T : ℝ} (ht : 1 ≤ T) (u : Output J) :
    within R d T u ↔ ∃ z : Fin n → ℤ, (∀ i, heightOne (z i:ℝ) (T^d)) ∧
      R (fun i => (z i:ℝ)) u := by
  simp_rw [integer_height,and_iff_right (one_le_pow₀ ht)]
  rfl

/-- The discretization has enough room for every stage of dimension descent. -/
def budget (n : ℕ) := cost n + 1
def heightExponent (n d : ℕ) := budget n * d

theorem choose_scale (n M : ℕ) {T : ℝ} (ht : 1 ≤ T) :
    ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧ T ≤ (N:ℝ)^budget n ∧
      (N:ℝ)^cost n ≤ ((M:ℝ)+2)^budget n * T := by
  let x := T ^ ((↑(budget n):ℝ)⁻¹)
  have hx : 1 ≤ x := Real.one_le_rpow ht (by positivity)
  have ht' : 0 ≤ T := zero_le_one.trans ht
  have he : x^budget n = T := Real.rpow_inv_natCast_pow ht' (Nat.succ_ne_zero _)
  let N := M + ⌈x⌉₊
  have hl : x ≤ (N:ℝ) := by
    unfold N
    rw [Nat.cast_add]
    exact (Nat.le_ceil x).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hn : 1 ≤ (N:ℝ) := hx.trans hl
  have hu : (N:ℝ) ≤ ((M:ℝ)+2)*x := by
    unfold N
    rw [Nat.cast_add]
    nlinarith [Nat.ceil_lt_add_one (zero_le_one.trans hx)]
  refine ⟨N,Nat.le_add_right ..,by exact_mod_cast hn,?_,?_⟩
  · exact he.symm.le.trans (pow_le_pow_left₀ (by linarith) hl _)
  · have h := pow_le_pow_left₀ (Nat.cast_nonneg N) hu (budget n)
    rw [mul_pow,he] at h
    exact (pow_le_pow_right₀ hn (Nat.le_succ _)).trans h

theorem at_scale {T : ℝ} {N : ℕ} (ht : 1 ≤ T) (hs : T ≤ (N:ℝ)^budget n)
    {R : Space n → Output J → Prop} {u : Output J} (h : within R d T u) :
    ∃ x, boundedInteger N (heightExponent n d) x ∧ R x u := by
  obtain ⟨z,hz,hr⟩ := (height_witness R ht u).mp h
  refine ⟨_,⟨z,fun i => ?_,rfl⟩,hr⟩
  rw [heightExponent,pow_mul]
  exact ((integer_height _ _).mp (hz i)).2.trans
    (pow_le_pow_left₀ (zero_le_one.trans ht) hs _)

end EAC.ResultI.Count.HP
end
