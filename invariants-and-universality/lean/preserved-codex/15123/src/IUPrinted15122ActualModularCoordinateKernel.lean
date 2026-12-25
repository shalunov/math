import Mathlib.Order.ModularLattice

namespace InvariantsUniversality.ResidualDetector

universe u v

/-- A finitary algebraic signature. Arity zero is allowed, so
designated constants are included. -/
structure Signature where
  Op : Type v
  arity : Op → ℕ

class AlgebraOf (σ : Signature.{v}) (A : Type u) where
  eval : (o : σ.Op) → (Fin (σ.arity o) → A) → A

variable {σ : Signature.{v}} {A D H : Type u}

instance [AlgebraOf σ A] [AlgebraOf σ D] : AlgebraOf σ (A × D) where
  eval o a := (AlgebraOf.eval (σ := σ) (A := A) o (fun i => (a i).1),
    AlgebraOf.eval (σ := σ) (A := D) o (fun i => (a i).2))

/-- Homomorphism for every operation of the actual signature. -/
structure Hom (σ : Signature.{v}) (A H : Type u) [AlgebraOf σ A] [AlgebraOf σ H] where
  toFun : A → H
  preserves : ∀ (o : σ.Op) (a : Fin (σ.arity o) → A),
    toFun (AlgebraOf.eval o a) = AlgebraOf.eval o (fun i => toFun (a i))

/-- An equivalence relation compatible with all operations, not a
relation on arbitrary chosen fibers of a map. -/
structure Congruence (σ : Signature.{v}) (A : Type u) [AlgebraOf σ A] where
  Rel : A → A → Prop
  refl : ∀ a, Rel a a
  symm : ∀ {a b}, Rel a b → Rel b a
  trans : ∀ {a b c}, Rel a b → Rel b c → Rel a c
  compatible : ∀ (o : σ.Op) (a b : Fin (σ.arity o) → A),
    (∀ i, Rel (a i) (b i)) → Rel (AlgebraOf.eval o a) (AlgebraOf.eval o b)

namespace Congruence
variable [AlgebraOf σ A]

theorem extensional {c d : Congruence σ A} (h : ∀ a b, c.Rel a b ↔ d.Rel a b) : c = d := by
  have hRel : c.Rel = d.Rel := funext (fun a => funext (fun b => propext (h a b)))
  cases c
  cases d
  cases hRel
  rfl

instance : PartialOrder (Congruence σ A) where
  le c d := ∀ ⦃a b⦄, c.Rel a b → d.Rel a b
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := extensional (fun _ _ => ⟨fun h => h₁ h,fun h => h₂ h⟩)

private def meet (c d : Congruence σ A) : Congruence σ A where
  Rel a b := c.Rel a b ∧ d.Rel a b
  refl a := ⟨c.refl a,d.refl a⟩
  symm h := ⟨c.symm h.1,d.symm h.2⟩
  trans h k := ⟨c.trans h.1 k.1,d.trans h.2 k.2⟩
  compatible o a b h := ⟨c.compatible o a b (fun i => (h i).1),
    d.compatible o a b (fun i => (h i).2)⟩

/-- The actual generated join: intersection of all compatible
equivalence relations containing the two given congruences. -/
private def join (c d : Congruence σ A) : Congruence σ A where
  Rel a b := ∀ e : Congruence σ A, c ≤ e → d ≤ e → e.Rel a b
  refl a e _ _ := e.refl a
  symm h e hc hd := e.symm (h e hc hd)
  trans h k e hc hd := e.trans (h e hc hd) (k e hc hd)
  compatible o a b h e hc hd := e.compatible o a b (fun i => h i e hc hd)

instance : Lattice (Congruence σ A) where
  __ := (inferInstance : PartialOrder (Congruence σ A))
  inf := meet
  sup := join
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h,h₂ h⟩
  le_sup_left _ _ _ _ h e hc _ := hc h
  le_sup_right _ _ _ _ h e _ hd := hd h
  sup_le _ _ e hc hd _ _ h := h e hc hd

@[simp] theorem meet_rel (c d : Congruence σ A) (a b : A) :
    (c ⊓ d).Rel a b ↔ c.Rel a b ∧ d.Rel a b := Iff.rfl

end Congruence

namespace Hom
variable [AlgebraOf σ A] [AlgebraOf σ D] [AlgebraOf σ H]

def ker (f : Hom σ A H) : Congruence σ A where
  Rel a b := f.toFun a = f.toFun b
  refl _ := rfl
  symm h := h.symm
  trans h k := h.trans k
  compatible o a b h := by
    rw [f.preserves o a,f.preserves o b]
    exact congrArg (AlgebraOf.eval (σ := σ) (A := H) o) (funext h)

private def firstFactor : Congruence σ (A × D) where
  Rel a b := a.2 = b.2
  refl _ := rfl
  symm h := h.symm
  trans h k := h.trans k
  compatible o a b h := congrArg (AlgebraOf.eval (σ := σ) (A := D) o) (funext h)

private def secondFactor : Congruence σ (A × D) where
  Rel a b := a.1 = b.1
  refl _ := rfl
  symm h := h.symm
  trans h k := h.trans k
  compatible o a b h := congrArg (AlgebraOf.eval (σ := σ) (A := A) o) (funext h)

private def coordinateKernel (f : Hom σ (A × D) H) : Congruence σ (A × D) :=
  f.ker ⊓ firstFactor

private def extendAlongSecond (f : Hom σ (A × D) H) : Congruence σ (A × D) :=
  f.coordinateKernel ⊔ secondFactor

private theorem modular_recovers_coordinate
    [IsModularLattice (Congruence σ (A × D))] (f : Hom σ (A × D) H) :
    f.extendAlongSecond ⊓ firstFactor = f.coordinateKernel := by
  have h : secondFactor ⊓ firstFactor ≤ f.coordinateKernel := by
    intro a b hab
    have e : a = b := Prod.ext hab.1 hab.2
    cases e
    exact f.coordinateKernel.refl a
  change (f.coordinateKernel ⊔ secondFactor) ⊓ firstFactor = f.coordinateKernel
  exact (sup_inf_assoc_of_le secondFactor (inf_le_right :
    f.coordinateKernel ≤ firstFactor)).trans (sup_eq_left.mpr h)

private theorem replace_background (f : Hom σ (A × D) H) (x y : A) (d d' : D)
    (h : f.extendAlongSecond.Rel (x,d) (y,d)) :
    f.extendAlongSecond.Rel (x,d') (y,d') := by
  have hβ : secondFactor ≤ f.extendAlongSecond := le_sup_right
  have hL : f.extendAlongSecond.Rel (x,d') (x,d) :=
    hβ (show secondFactor.Rel (x,d') (x,d) from rfl)
  have hR : f.extendAlongSecond.Rel (y,d) (y,d') :=
    hβ (show secondFactor.Rel (y,d) (y,d') from rfl)
  exact f.extendAlongSecond.trans hL (f.extendAlongSecond.trans h hR)

private def inducedCoordinateCongruence (f : Hom σ (A × D) H) (d₀ : D) :
    Congruence σ A where
  Rel a b := f.extendAlongSecond.Rel (a,d₀) (b,d₀)
  refl a := f.extendAlongSecond.refl (a,d₀)
  symm h := f.extendAlongSecond.symm h
  trans h k := f.extendAlongSecond.trans h k
  compatible o a b h := by
    let z := AlgebraOf.eval (σ := σ) (A := D) o (fun _ => d₀)
    have hc : f.extendAlongSecond.Rel (AlgebraOf.eval (σ := σ) (A := A) o a,z)
        (AlgebraOf.eval (σ := σ) (A := A) o b,z) :=
      f.extendAlongSecond.compatible o (fun i => (a i,d₀)) (fun i => (b i,d₀)) h
    exact f.replace_background _ _ z d₀ hc

/-- The kernel of every first-coordinate slice is the same actual
algebra congruence. The slices themselves need not be homomorphisms. -/
theorem actual_modular_coordinate_kernel
    [IsModularLattice (Congruence σ (A × D))] (f : Hom σ (A × D) H) (d₀ : D) :
    ∃ θ : Congruence σ A,
      ∀ (x y : A) (d : D), f.toFun (x,d) = f.toFun (y,d) ↔ θ.Rel x y := by
  refine ⟨f.inducedCoordinateCongruence d₀,?_⟩
  intro x y d
  constructor
  · intro h
    have hk : f.coordinateKernel.Rel (x,d) (y,d) := ⟨h,rfl⟩
    have he : f.extendAlongSecond.Rel (x,d) (y,d) :=
      (show f.coordinateKernel ≤ f.extendAlongSecond from le_sup_left) hk
    exact f.replace_background x y d d₀ he
  · intro h
    have he : f.extendAlongSecond.Rel (x,d) (y,d) :=
      f.replace_background x y d₀ d h
    have hk : (f.extendAlongSecond ⊓ firstFactor).Rel (x,d) (y,d) := ⟨he,rfl⟩
    rw [f.modular_recovers_coordinate] at hk
    exact (show f.toFun (x,d) = f.toFun (y,d) ∧ d = d from hk).1

theorem coordinate_kernel_independent_background
    [IsModularLattice (Congruence σ (A × D))] (f : Hom σ (A × D) H)
    (x y : A) (d d' : D) : f.toFun (x,d) = f.toFun (y,d) ↔ f.toFun (x,d') = f.toFun (y,d') := by
  obtain ⟨θ,h⟩ := f.actual_modular_coordinate_kernel d
  exact (h x y d).trans (h x y d').symm

end Hom
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.Hom.actual_modular_coordinate_kernel
#print axioms InvariantsUniversality.ResidualDetector.Hom.coordinate_kernel_independent_background
