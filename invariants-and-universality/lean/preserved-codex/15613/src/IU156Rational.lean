module
public import IU156OddPrime

/-! Corollary 15.6.3. Nth roots in a rational split group.
After fixing the unique complement parameter, the translation equation
has operator n + R with R³ = 0. Work in the invariant subspace itself. -/
@[expose] public section
open Multiplicative
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Truncated
noncomputable section
variable {T U : Type u} [AddCommGroup T] [AddCommGroup U] [Module ℚ T] [Module ℚ U]

theorem divide (n : ℕ) (hn : 0 < n) (y : T) : ∃! x : T, n • x = y := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨(n : ℚ)⁻¹ • y,?_,?_⟩
  · change n • ((n : ℚ)⁻¹ • y) = y
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,mul_inv_cancel₀ hn',one_smul]
  · intro z hz
    rw [← hz,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,inv_mul_cancel₀ hn',one_smul]

theorem invert (n : ℕ) (hn : 0 < n) (R : T →+ T) (hR : ∀ x, R (R (R x)) = 0)
    (y : T) : ∃! x : T, n • x + R x = y := by
  let S (x : T) := n • (n • x) - n • R x + R (R x)
  have right (x) : n • S x + R (S x) = (n*n*n) • x := by
    dsimp only [S]
    simp only [mul_smul,smul_add,smul_sub,map_add,map_sub,map_nsmul,hR]
    abel
  have left (x) : S (n • x + R x) = (n*n*n) • x := by
    dsimp only [S]
    simp only [mul_smul,smul_add,map_add,map_nsmul,hR]
    abel
  have hn3 := Nat.mul_pos (Nat.mul_pos hn hn) hn
  obtain ⟨z,hz,_⟩ := divide _ hn3 y
  have he : n • S z + R (S z) = y := (right z).trans hz
  refine ⟨S z,he,?_⟩
  intro x hx
  apply (divide _ hn3 (S y)).unique
  · exact (left x).symm.trans (congrArg S hx)
  · exact (left (S z)).symm.trans (congrArg S he)

theorem invert_sum (n : ℕ) (hn : 0 < n) (D : T →+ T) (h : ∀ x, D (D (D x)) = 0)
    (y : T) : ∃! x : T, n • x + n.choose 2 • D x + n.choose 3 • D (D x) = y := by
  let R : T →+ T := n.choose 2 • D + n.choose 3 • D.comp D
  have R_apply (x : T) : R x = n.choose 2 • D x + n.choose 3 • D (D x) := rfl
  have hR (x : T) : R (R (R x)) = 0 := by
    simp only [R_apply,
      map_add,map_nsmul,h,map_zero,smul_zero,zero_add]
  simp only [add_assoc]
  exact invert n hn R hR y

theorem seed_roots (f : Multiplicative U →* MulAut (Multiplicative T))
    (h : ∀ v x, delta f v (delta f v (delta f v x)) = 0) : Small.Roots (Split.Seed f) := by
  intro n hn y
  obtain ⟨v,hv,hvu⟩ := divide _ hn y.right.toAdd
  obtain ⟨m,hm,hmu⟩ := invert_sum _ hn (delta f v) (h v) y.left.toAdd
  refine ⟨⟨ofAdd m,ofAdd v⟩,?_,?_⟩
  · apply SemidirectProduct.ext <;> apply toAdd.injective
    · rw [power_left _ h]
      exact hm
    · rw [power_right]
      exact hv
  · intro x hx
    have hvx : x.right.toAdd = v := by
      apply hvu
      rw [← power_right,hx]
    apply SemidirectProduct.ext <;> apply toAdd.injective
    · apply hmu
      rw [← hvx,← power_left _ h,hx]
    · exact hvx

theorem roots : Small.Roots (Seed.{u} ℚ) := seed_roots _ (nil_delta ℚ)

theorem restricted_roots {X : Type u} (T : Submodule ℚ (X → M.{u} ℚ))
    (U : Submodule ℚ (X → V.{u} ℚ))
    (hinv : ∀ v ∈ U, ∀ m ∈ T, Split.act (φ ℚ) v m ∈ T) :
    Small.Roots (Split.Restricted (φ ℚ) T U hinv) := by
  apply seed_roots
  intro v x
  apply Subtype.ext
  funext i
  exact nil_delta ℚ (v.val i) (x.val i)

#print axioms invert
#print axioms roots
#print axioms restricted_roots
end
end IU.Root.Ch17.JointGroups.Boundary.Truncated
