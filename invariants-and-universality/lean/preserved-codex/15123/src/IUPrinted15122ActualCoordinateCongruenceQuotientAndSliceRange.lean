import IUPrinted15122ActualModularCoordinateKernel
import Mathlib.SetTheory.Cardinal.Finite

namespace InvariantsUniversality.ResidualDetector

universe u v
variable {σ : Signature.{v}} {A D H : Type u}

namespace Congruence
variable [AlgebraOf σ A]

/-- The underlying equivalence relation of an actual compatible congruence. -/
def coordinateSetoid (θ : Congruence σ A) : Setoid A where
  r := θ.Rel
  iseqv := ⟨θ.refl, fun h => θ.symm h, fun h k => θ.trans h k⟩

end Congruence

namespace Hom
variable [AlgebraOf σ A] [AlgebraOf σ D] [AlgebraOf σ H]

/-- A coordinate slice is only a function; its range is in bijection
with the quotient by the actual congruence furnished by the coordinate lemma. -/
noncomputable def coordinateQuotientEquivSliceRange
    (f : Hom σ (A × D) H) (θ : Congruence σ A)
    (hθ : ∀ (a b : A) (d : D), f.toFun (a,d) = f.toFun (b,d) ↔ θ.Rel a b)
    (d : D) :
    Quotient θ.coordinateSetoid ≃ Set.range (fun a : A => f.toFun (a,d)) := by
  let s := θ.coordinateSetoid
  let g : Quotient s → Set.range (fun a : A => f.toFun (a,d)) :=
    Quotient.lift (s := s) (fun a => ⟨f.toFun (a,d), ⟨a,rfl⟩⟩)
      (fun a b h => Subtype.ext ((hθ a b d).2 h))
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    have hxy : f.toFun (x,d) = f.toFun (y,d) :=
      congrArg (fun q : Set.range (fun a : A => f.toFun (a,d)) => q.val) h
    exact Quotient.sound ((hθ x y d).1 hxy)
  · intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨Quotient.mk s x, Subtype.ext hx⟩

/-- The single original coordinate congruence gives the exact size
of the slice range at every background, without any hypothesis
that a slice is an algebra homomorphism. -/
theorem actual_modular_coordinate_slice_quotients
    [IsModularLattice (Congruence σ (A × D))]
    (f : Hom σ (A × D) H) (d₀ : D) :
    ∃ θ : Congruence σ A,
      (∀ (a b : A) (d : D), f.toFun (a,d) = f.toFun (b,d) ↔ θ.Rel a b) ∧
      ∀ d : D, Nat.card (Quotient θ.coordinateSetoid) =
        Nat.card (Set.range (fun a : A => f.toFun (a,d))) := by
  obtain ⟨θ,hθ⟩ := f.actual_modular_coordinate_kernel d₀
  exact ⟨θ,hθ,fun d => Nat.card_congr (f.coordinateQuotientEquivSliceRange θ hθ d)⟩

/-- The printed minimal-quotient comparison: a finite target no larger
than any quotient separating the chosen pair is exhausted by any of
its actual coordinate slices which distinguishes that pair. -/
theorem actual_coordinate_slice_surjective_of_minimal_quotient
    [IsModularLattice (Congruence σ (A × D))] [Finite H]
    (f : Hom σ (A × D) H) (z w : A) (d : D)
    (hsep : f.toFun (z,d) ≠ f.toFun (w,d))
    (hmin : ∀ θ : Congruence σ A, ¬ θ.Rel z w → Nat.card H ≤ Nat.card (Quotient θ.coordinateSetoid)) :
    Function.Surjective (fun a : A => f.toFun (a,d)) := by
  obtain ⟨θ,hθ,hCard⟩ := f.actual_modular_coordinate_slice_quotients d
  have hne : ¬ θ.Rel z w := fun h => hsep ((hθ z w d).2 h)
  have hle : Nat.card H ≤ Nat.card (Set.range (fun a : A => f.toFun (a,d))) := by
    rw [← hCard d]
    exact hmin θ hne
  let inc : Set.range (fun a : A => f.toFun (a,d)) → H := Subtype.val
  have hi : Function.Injective inc := fun _ _ h => Subtype.ext h
  have ho : Function.Surjective inc := (hi.bijective_of_nat_card_le hle).2
  intro y
  obtain ⟨q,hq⟩ := ho y
  obtain ⟨x,hx⟩ := q.property
  exact ⟨x,hx.trans hq⟩

end Hom
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.Hom.actual_modular_coordinate_slice_quotients
#print axioms InvariantsUniversality.ResidualDetector.Hom.actual_coordinate_slice_surjective_of_minimal_quotient
