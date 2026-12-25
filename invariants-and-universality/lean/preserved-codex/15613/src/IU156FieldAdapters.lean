module
public import IU156Rings
public import IU156Derivation
public import Mathlib.Algebra.Algebra.Bilinear

/-!
Theorem 15.6.1, pp. 297–298. The common vector-space construction
gives an associative product when all triples vanish, and a Lie bracket
when also every square vanishes. These conversions keep every identity.
-/
@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section

def FieldHost {K : Type u} [Field K] (c : Cardinal.{u})
    (E : Set (AdditiveWord K × AdditiveWord K)) (lie : Bool) : Prop :=
  ∃ (B : Type u) (_ : AddCommGroup B) (_ : Module K B) (F : B →ₗ[K] B →ₗ[K] B),
    Cardinal.mk B ≤ c ∧ (∀ x y z, F (F x y) z = 0) ∧ (∀ x y z, F x (F y z) = 0) ∧
    (lie = true → ∀ x, F x x = 0) ∧
    AdditiveModels E (fun x y => F x y) (fun k x => k • x) ∧
    ∀ (A : Type u) [AddCommGroup A] [Module K A] (G : A →ₗ[K] A →ₗ[K] A),
      Cardinal.mk A ≤ c → (∀ x y z, G (G x y) z = 0) → (∀ x y z, G x (G y z) = 0) →
      (lie = true → ∀ x, G x x = 0) →
      AdditiveModels E (fun x y => G x y) (fun k x => k • x) →
      ∃ e : A →ₗ[K] B, Function.Injective e ∧ ∀ x y, F (e x) (e y) = e (G x y)

variable {K : Type u} [Field K] {c : Cardinal.{u}} {E : Set (AdditiveWord K × AdditiveWord K)}

/-- With both bracketings zero, the bilinear host is an associative
nonunital algebra. Every guest in the variety has both bracketings zero
by associativity and the assumed law. -/
theorem algebra_of_field_host (h : FieldHost c E false)
    (law : ∀ (A : Type u) [NonUnitalRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A],
      AlgebraModels K E A → ∀ x y z : A, x * y * z = 0) :
    ∃ (B : Type u) (_ : NonUnitalRing B) (_ : Module K B)
      (_ : IsScalarTower K B B) (_ : SMulCommClass K B B),
      Cardinal.mk B ≤ c ∧ AlgebraModels K E B ∧
        ∀ (A : Type u) [NonUnitalRing A] [Module K A]
          [IsScalarTower K A A] [SMulCommClass K A A],
          Cardinal.mk A ≤ c → AlgebraModels K E A →
          ∃ e : A →ₗ[K] B, Function.Injective e ∧ ∀ x y, e (x * y) = e x * e y := by
  obtain ⟨B, badd, bmod, F, hB, l, r, _, hE, recv⟩ := h
  let : NonUnitalRing B :=
    { badd with
      mul := fun x y => F x y
      zero_mul := fun y => show F 0 y = 0 by rw [map_zero, LinearMap.zero_apply]
      mul_zero := fun x => map_zero (F x)
      left_distrib := fun x y z => map_add (F x) y z
      right_distrib := fun x y z => show F (x + y) z = F x z + F y z by rw [map_add, LinearMap.add_apply]
      mul_assoc := fun x y z => (l x y z).trans (r x y z).symm }
  let : IsScalarTower K B B :=
    ⟨fun k x y => show F (k • x) y = k • F x y by rw [map_smul, LinearMap.smul_apply]⟩
  let : SMulCommClass K B B := ⟨fun k x y => (map_smul (F x) k y).symm⟩
  refine ⟨B, inferInstance, bmod, inferInstance, inferInstance, hB, hE, ?_⟩
  intro A _ _ _ _ hA ha
  have left := law A ha
  have right (x y z : A) : x * (y * z) = 0 := (mul_assoc x y z).symm.trans (left x y z)
  obtain ⟨e, he, hm⟩ := recv A (LinearMap.mul K A) hA left right (by simp) ha
  exact ⟨e, he, fun x y => (hm x y).symm⟩

/-- Vanishing of both nested products gives Jacobi, and alternation is
the diagonal test. For guests skew symmetry gives the other bracketing
from the law, including in characteristic two. -/
theorem lie_of_field_host (h : FieldHost c E true)
    (law : ∀ (A : Type u) [LieRing A] [LieAlgebra K A],
      LieModels E A → ∀ x y z : A, ⁅⁅x, y⁆, z⁆ = 0) :
    ∃ (B : Type u) (_ : LieRing B) (_ : LieAlgebra K B),
      Cardinal.mk B ≤ c ∧ LieModels E B ∧
        ∀ (A : Type u) [LieRing A] [LieAlgebra K A],
          Cardinal.mk A ≤ c → LieModels E A →
          ∃ e : A →ₗ[K] B, Function.Injective e ∧ ∀ x y, e ⁅x, y⁆ = ⁅e x, e y⁆ := by
  obtain ⟨B, badd, bmod, F, hB, l, r, alt, hE, recv⟩ := h
  let : LieRing B :=
    { badd with
      bracket := fun x y => F x y
      add_lie := fun x y z => by rw [map_add, LinearMap.add_apply]
      lie_add := fun x y z => map_add (F x) y z
      lie_self := alt rfl
      leibniz_lie := fun x y z => by rw [r, l, r, add_zero] }
  let : LieAlgebra K B :=
    { bmod with lie_smul := fun k x y => map_smul (F x) k y }
  refine ⟨B, inferInstance, inferInstance, hB, hE, ?_⟩
  intro A _ _ hA ha
  let G : A →ₗ[K] A →ₗ[K] A :=
    LinearMap.mk₂ K (fun x y : A => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul
  have left := law A ha
  have right (x y z : A) : ⁅x, ⁅y, z⁆⁆ = 0 := by rw [← lie_skew x _, left, neg_zero]
  obtain ⟨e, he, hm⟩ := recv A G hA left right (fun _ => lie_self) ha
  exact ⟨e, he, fun x y => (hm x y).symm⟩

#print axioms algebra_of_field_host
#print axioms lie_of_field_host
end
end IU.Root.Ch17.JointGroups.Boundary
