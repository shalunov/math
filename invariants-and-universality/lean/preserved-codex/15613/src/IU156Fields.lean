module
public import IU156FieldHost

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section
variable {K : Type u} [Field K] {c : Cardinal.{u}} (E : Set (AdditiveWord K × AdditiveWord K))

def AlgebraLaw : Prop :=
  ∀ (A : Type u) [NonUnitalRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A],
    AlgebraModels K E A → ∀ x y z : A, x * y * z = 0

def LieLaw : Prop :=
  ∀ (A : Type u) [LieRing A] [LieAlgebra K A],
    LieModels E A → ∀ x y z : A, ⁅⁅x, y⁆, z⁆ = 0

/-- Theorem 15.6.1, the entire associative algebra case over the given field. -/
theorem algebra_boundary (hc : c.IsRegular) (huc : ℵ₀ < c) (hK : Cardinal.mk K ≤ c) :
    (AlgebraLaw E → HypothesisA c →
      ∃ (B : Type u) (_ : NonUnitalRing B) (_ : Module K B)
        (_ : IsScalarTower K B B) (_ : SMulCommClass K B B),
        Cardinal.mk B ≤ c ∧ AlgebraModels K E B ∧
          ∀ (A : Type u) [NonUnitalRing A] [Module K A]
            [IsScalarTower K A A] [SMulCommClass K A A],
            Cardinal.mk A ≤ c → AlgebraModels K E A →
            ∃ e : A →ₗ[K] B, Function.Injective e ∧ ∀ x y, e (x * y) = e x * e y) ∧
    (¬ AlgebraLaw E → ∀ d, HypothesisB c d → Sharp c d (AlgebraCover c E)) := by
  refine ⟨fun h ha => algebra_of_field_host (field_host E false hc.1 hK ha) h,?_⟩
  intro h d hb
  unfold AlgebraLaw at h
  push Not at h
  obtain ⟨A,inst,mod,tower,comm,hA,a,z,b,hne⟩ := h
  exact algebra_negative_sharp hc huc hb hK hA a z b hne

/-- Theorem 15.6.1, the positive Lie algebra implication. -/
theorem lie_positive (hc : ℵ₀ ≤ c) (hK : Cardinal.mk K ≤ c) (h : LieLaw E) (ha : HypothesisA c) :
    ∃ (B : Type u) (_ : LieRing B) (_ : LieAlgebra K B),
      Cardinal.mk B ≤ c ∧ LieModels E B ∧
        ∀ (A : Type u) [LieRing A] [LieAlgebra K A],
          Cardinal.mk A ≤ c → LieModels E A →
          ∃ e : A →ₗ[K] B, Function.Injective e ∧ ∀ x y, e ⁅x, y⁆ = ⁅e x, e y⁆ :=
  lie_of_field_host (field_host E true hc hK ha) h

#print axioms algebra_boundary
#print axioms lie_positive
end
end IU.Root.Ch17.JointGroups.Boundary
