module
public import IU156SmallSeeds
public import IU156SmallEvery
public import IU156SmallClass

/-! Invariants and Universality, Corollary 15.6.3 (pp. 302–303).
Each finite order is realized by a single split seed fixed before the
covering family is quantified. All guests have size exactly Λ. -/
@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
open IU.Root.Ch17.JointGroups.Boundary.Small
variable {c d : Cardinal.{u}}

private theorem odd_seed (hc : c.IsRegular) (huc : ℵ₀ < c) (hb : HypothesisB c d)
    (p : ℕ) [Fact p.Prime] [NeZero (2 : ZMod p)] {m : ℕ}
    (hm : Exact m (Truncated.Seed.{u} (ZMod p))) :
    ∃ (S : Type u) (_ : Group S), Cardinal.mk S = ↑(p ^ 4 : ℕ) ∧ Splits S ∧
      Lower c d (fun G _ => Group.nilpotencyClass G = 3 ∧ Monoid.exponent G = m ∧
        Splits G ∧ InPower S G) := by
  refine ⟨Truncated.Seed.{u} (ZMod p),inferInstance,Truncated.finite_size p,?_,?_⟩
  · exact ⟨Truncated.M (ZMod p),Truncated.V (ZMod p),inferInstance,inferInstance,
      Truncated.φ _,⟨MulEquiv.refl _⟩⟩
  · exact (odd_power hc huc hb p hm).mono fun _ _ h =>
      ⟨h.1.nil,h.2.1.exp,h.2.2.2,h.2.2.1⟩

/-- Corollary 15.6.3. The bound for all exponents, the refinements
at 4, primes at least 5, and 9, and the uniquely divisible case. -/
theorem sharp_small (hc : c.IsRegular) (huc : ℵ₀ < c) (hb : HypothesisB c d) :
    (∀ m : ℕ, 3 ≤ m → Lower c d (fun G _ =>
      Group.nilpotencyClass G = 3 ∧ Monoid.exponent G = m)) ∧
    (∃ (S : Type u) (_ : Group S), Cardinal.mk S = 64 ∧ SplitsTwo S ∧
      Lower c d (fun G _ => Group.nilpotencyClass G = 3 ∧ Monoid.exponent G = 4 ∧
        SplitsTwo G ∧ InPower S G)) ∧
    (∀ p : ℕ, Nat.Prime p → 5 ≤ p →
      ∃ (S : Type u) (_ : Group S), Cardinal.mk S = ↑(p ^ 4 : ℕ) ∧ Splits S ∧
        Lower c d (fun G _ => Group.nilpotencyClass G = 3 ∧ Monoid.exponent G = p ∧
          Splits G ∧ InPower S G)) ∧
    (∃ (S : Type u) (_ : Group S), Cardinal.mk S = ↑(3 ^ 4 : ℕ) ∧ Splits S ∧
      Lower c d (fun G _ => Group.nilpotencyClass G = 3 ∧ Monoid.exponent G = 9 ∧
        Splits G ∧ InPower S G)) ∧
    Lower c d (fun G _ => Group.nilpotencyClass G = 3 ∧
      Splits G ∧ Roots G ∧ TorsionFree G) := by
  let := Truncated.odd_two 3 le_rfl
  have h4 := exponent_four hc huc hb
  have h9 := odd_power hc huc hb 3 Truncated.exponent_nine
  have hp (p : ℕ) (h : Nat.Prime p) (h5 : 5 ≤ p) : ExLower c d p := by
    let : Fact p.Prime := ⟨h⟩
    let := Truncated.odd_two p (by omega)
    exact (odd_power hc huc hb p (Truncated.large_exponent p h5)).mono
      fun _ _ a => ⟨a.1,a.2.1⟩
  refine ⟨?_,?_,?_,odd_seed hc huc hb 3 Truncated.exponent_nine,?_⟩
  · intro m hm
    have e : Lower c d (fun G _ => Three G ∧ Exact m G) := every hc.1
      (exponent_three hc huc hb) (h4.mono fun _ _ a => ⟨a.1,a.2.1⟩)
      (h9.mono fun _ _ a => ⟨a.1,a.2.1⟩) hp m hm
    exact e.mono fun _ _ a => ⟨a.1.nil,a.2.exp⟩
  · refine ⟨Two.Seed.{u},inferInstance,Two.card,?_,?_⟩
    · exact ⟨Two.M,Two.V,inferInstance,inferInstance,Two.φ,Two.elemM,Two.elemV,
        ⟨MulEquiv.refl _⟩⟩
    · exact h4.mono fun _ _ a => ⟨a.1.nil,a.2.1.exp,a.2.2.2,a.2.2.1⟩
  · intro p h h5
    let : Fact p.Prime := ⟨h⟩
    let := Truncated.odd_two p (by omega)
    exact odd_seed hc huc hb p (Truncated.large_exponent p h5)
  · exact (rational hc huc hb).mono fun _ _ a => ⟨a.1.nil,a.2⟩

#print axioms sharp_small
end IU.Root.Ch17.JointGroups.Boundary
