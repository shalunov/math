import IUPrinted15122ActualModularTwoOntoSlicesTermCondition

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section
variable {σ : Signature.{v}} {A D H : Type u} [AlgebraOf σ A]

namespace Congruence

/-- The actual total/total term condition modulo this congruence. -/
def TermAbelianModulo (c : Congruence σ A) : Prop :=
  ∀ {m n : ℕ} (t : Term σ (Fin m ⊕ Fin n))
    (x x' : Fin m → A) (y y' : Fin n → A),
    c.Rel (t.eval (Sum.elim x y)) (t.eval (Sum.elim x y')) →
    c.Rel (t.eval (Sum.elim x' y)) (t.eval (Sum.elim x' y'))

/-- The exact original δ_A=[1_A,1_A]: the least congruence modulo
which the total/total term condition holds. -/
def totalCommutator : Congruence σ A where
  Rel a b := ∀ c : Congruence σ A, c.TermAbelianModulo → c.Rel a b
  refl a c _ := c.refl a
  symm h c hc := c.symm (h c hc)
  trans h k c hc := c.trans (h c hc) (k c hc)
  compatible o a b h c hc := c.compatible o a b (fun i => h i c hc)

theorem totalCommutator_term_condition :
    (totalCommutator (σ := σ) (A := A)).TermAbelianModulo :=
  fun t x x' y y' h c hc => hc t x x' y y' (h c hc)

theorem totalCommutator_le_of_modAbelian (c : Congruence σ A) (hc : c.TermAbelianModulo) :
    totalCommutator ≤ c := fun _ _ h => h c hc

end Congruence

namespace Hom
open Congruence

variable [AlgebraOf σ D] [AlgebraOf σ H]

/-- Every actual homomorphism into an abelian algebra has abelian
kernel in the exact term-condition sense. -/
theorem ker_termAbelianModulo (f : Hom σ A H) (hAb : TermAbelian σ H) :
    f.ker.TermAbelianModulo := by
  intro m n t x x' y y' he
  have read (a : Fin m → A) (b : Fin n → A) :
      f.toFun (t.eval (Sum.elim a b)) =
        t.eval (Sum.elim (fun i => f.toFun (a i)) (fun i => f.toFun (b i))) :=
    (Term.eval_hom f t (Sum.elim a b)).trans
      (congrArg (fun q : Fin m ⊕ Fin n → H => t.eval q)
        (funext (fun i => by cases i <;> rfl)))
  have e := (read x y).symm.trans ((show f.toFun (t.eval (Sum.elim x y)) =
    f.toFun (t.eval (Sum.elim x y')) from he).trans (read x y'))
  have k := hAb t (fun i => f.toFun (x i)) (fun i => f.toFun (x' i))
    (fun i => f.toFun (y i)) (fun i => f.toFun (y' i)) e
  exact (read x' y).trans (k.trans (read x' y').symm)

/-- The actual coordinate congruence induced by a map to an abelian
algebra is abelian modulo itself. All term evaluations take place in
the actual product; changing the common background is justified by
the previous modular-coordinate lemma. -/
theorem induced_coordinate_termAbelian
    [IsModularLattice (Congruence σ (A × D))]
    (f : Hom σ (A × D) H) (hAb : TermAbelian σ H)
    (θ : Congruence σ A)
    (hθ : ∀ (x y : A) (d : D), f.toFun (x,d) = f.toFun (y,d) ↔ θ.Rel x y)
    (d₀ : D) : θ.TermAbelianModulo := by
  intro m n t x x' y y' hTop
  let w : D := t.eval (fun _ => d₀)
  let p (a : Fin m → A) (b : Fin n → A) : Fin m ⊕ Fin n → A × D :=
    Sum.elim (fun i => (a i,d₀)) (fun i => (b i,d₀))
  have hEval (a : Fin m → A) (b : Fin n → A) :
      t.eval (p a b) = (t.eval (Sum.elim a b),w) := by
    rw [Term.eval_prod]
    exact Prod.ext
      (congrArg (fun q : Fin m ⊕ Fin n → A => t.eval q)
        (funext (fun i => by cases i <;> rfl)))
      (congrArg (fun q : Fin m ⊕ Fin n → D => t.eval q)
        (funext (fun i => by cases i <;> rfl)))
  have h₁ : f.ker.Rel (t.eval (p x y)) (t.eval (p x y')) := by
    rw [hEval x y,hEval x y']
    exact (hθ _ _ w).mpr hTop
  have h₂ : f.ker.Rel (t.eval (p x' y)) (t.eval (p x' y')) :=
    f.ker_termAbelianModulo hAb t
      (fun i => (x i,d₀)) (fun i => (x' i,d₀))
      (fun i => (y i,d₀)) (fun i => (y' i,d₀)) h₁
  rw [hEval x' y,hEval x' y'] at h₂
  exact (hθ _ _ w).mp h₂

theorem kills_delta_in_first_coordinate
    [IsModularLattice (Congruence σ (A × D))]
    (f : Hom σ (A × D) H) (hAb : TermAbelian σ H) (d : D) {x y : A}
    (hxy : (totalCommutator (σ := σ) (A := A)).Rel x y) :
    f.toFun (x,d) = f.toFun (y,d) := by
  obtain ⟨θ,hθ⟩ := f.actual_modular_coordinate_kernel d
  exact (hθ x y d).mpr (hxy θ (f.induced_coordinate_termAbelian hAb θ hθ d))

/-- The original δ² comparison, proved at both actual coordinates. -/
theorem kills_original_delta_square
    [IsModularLattice (Congruence σ (A × A))]
    (f : Hom σ (A × A) H) (hAb : TermAbelian σ H) {a a' b b' : A}
    (ha : (totalCommutator (σ := σ)).Rel a a')
    (hb : (totalCommutator (σ := σ)).Rel b b') :
    f.toFun (a,b) = f.toFun (a',b') := by
  let swap : Hom σ (A × A) H :=
    ⟨fun x => f.toFun (x.2,x.1),fun o x => f.preserves o (fun i => ((x i).2,(x i).1))⟩
  exact (f.kills_delta_in_first_coordinate hAb b ha).trans
    (swap.kills_delta_in_first_coordinate hAb a' hb)

/-- The original δ³ comparison, proved on each of the same three
coordinates, with no general product-commutator axiom. -/
theorem kills_original_delta_cube
    [IsModularLattice (Congruence σ (A × (A × A)))]
    (f : Hom σ (A × (A × A)) H) (hAb : TermAbelian σ H) {a a' b b' c c' : A}
    (ha : (totalCommutator (σ := σ)).Rel a a')
    (hb : (totalCommutator (σ := σ)).Rel b b')
    (hc : (totalCommutator (σ := σ)).Rel c c') :
    f.toFun (a,b,c) = f.toFun (a',b',c') := by
  let s : Hom σ (A × (A × A)) H :=
    ⟨fun x => f.toFun (x.2.1,x.1,x.2.2),
      fun o x => f.preserves o (fun i => ((x i).2.1,(x i).1,(x i).2.2))⟩
  let t : Hom σ (A × (A × A)) H :=
    ⟨fun x => f.toFun (x.2.1,x.2.2,x.1),
      fun o x => f.preserves o (fun i => ((x i).2.1,(x i).2.2,(x i).1))⟩
  calc
    _ = f.toFun (a',b,c) := f.kills_delta_in_first_coordinate hAb (b,c) ha
    _ = f.toFun (a',b',c) := s.kills_delta_in_first_coordinate hAb (a',c) hb
    _ = _ := t.kills_delta_in_first_coordinate hAb (a',b') hc

end Hom
end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.Congruence.totalCommutator_term_condition
#print axioms InvariantsUniversality.ResidualDetector.Hom.kills_original_delta_square
#print axioms InvariantsUniversality.ResidualDetector.Hom.kills_original_delta_cube
