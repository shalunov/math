import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-! Compare the equations for the two products with Mathlib's structures,
on exactly the original additive group and with the original scalar action. -/
namespace Width
universe u v
variable {k : Type u} {A : Type v} [Field k] [ga : AddCommGroup A] [ma : Module k A]
  (m : A →ₗ[k] A →ₗ[k] A)

theorem jacobi_iff_leibniz (alt : ∀ x, m x x = 0) (x y z : A) :
    m (m x y) z + m (m y z) x + m (m z x) y = 0 ↔
      m x (m y z) = m (m x y) z + m y (m x z) := by
  have skew (a b : A) : m b a = -m a b := by
    have h := alt (a + b)
    simp only [map_add, LinearMap.add_apply, alt, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [skew x (m y z), skew x z, map_neg, LinearMap.neg_apply,
    skew y (m x z), neg_neg, add_right_comm, ← sub_eq_add_neg, sub_eq_zero, eq_comm]

theorem lie_iff_mathlib :
    ((∀ x, m x x = 0) ∧ (∀ x y z, m (m x y) z + m (m y z) x + m (m z x) y = 0)) ↔
    ∃ (R : LieRing A) (L : @LieAlgebra k A _ R), R.toAddCommGroup = ga ∧
      HEq (@LieAlgebra.toModule k A _ R L) ma ∧
      ∀ x y, @Bracket.bracket A A R.toBracket x y = m x y := by
  constructor
  · rintro ⟨alt, jac⟩
    let R : LieRing A :=
      { ga with
        bracket := fun x y => m x y
        add_lie := fun x y z => by change m (x + y) z = _; rw [map_add]; rfl
        lie_add := fun x => map_add (m x)
        lie_self := alt
        leibniz_lie := fun x y z => (jacobi_iff_leibniz m alt x y z).mp (jac x y z) }
    let L : @LieAlgebra k A _ R :=
      { ma with lie_smul := fun r x y => map_smul (m x) r y }
    exact ⟨R, L, rfl, HEq.rfl, fun _ _ => rfl⟩
  · rintro ⟨R, _, h, _, hm⟩
    subst ga
    have alt (x : A) : m x x = 0 := (hm x x).symm.trans (@LieRing.lie_self A R x)
    refine ⟨alt, fun x y z => (jacobi_iff_leibniz m alt x y z).mpr ?_⟩
    simp only [← hm]
    exact @LieRing.leibniz_lie A R x y z

theorem assoc_iff_mathlib :
    (∀ x y z, m (m x y) z = m x (m y z)) ↔
    ∃ R : NonUnitalRing A, R.toNonUnitalNonAssocRing.toAddCommGroup = ga ∧
      (letI := R
       IsScalarTower k A A ∧ SMulCommClass k A A ∧ ∀ x y, x * y = m x y) := by
  constructor
  · intro h
    let R : NonUnitalRing A :=
      { ga with
        mul := fun x y => m x y
        left_distrib := fun x => map_add (m x)
        right_distrib := fun x y z => by change m (x + y) z = _; rw [map_add]; rfl
        zero_mul := fun x => by change m 0 x = 0; rw [map_zero]; rfl
        mul_zero := fun x => map_zero (m x)
        mul_assoc := h }
    refine ⟨R, rfl, ?_, ?_, fun _ _ => rfl⟩
    · constructor
      intro r x y
      change m (r • x) y = r • m x y
      rw [map_smul]
      rfl
    · exact ⟨fun r x y => (map_smul (m x) r y).symm⟩
  · rintro ⟨R, _, _, _, hm⟩
    intro x y z
    simp only [← hm]
    exact mul_assoc x y z

end Width
