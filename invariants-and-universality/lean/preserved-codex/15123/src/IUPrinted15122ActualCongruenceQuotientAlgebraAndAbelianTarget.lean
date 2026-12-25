import IUPrinted15122ActualTotalCommutatorFinitePowerKernelComparisons
import IUPrinted15122ActualCoordinateCongruenceQuotientAndSliceRange
import Mathlib.Data.Quot

namespace InvariantsUniversality.ResidualDetector.Congruence

universe u v
noncomputable section
variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

/-- The original algebra quotient. Representatives are used only to
define the operations; compatibility proves the quotient law. -/
instance quotientAlgebra (c : Congruence σ A) :
    AlgebraOf σ (Quotient c.coordinateSetoid) where
  eval o a := Quotient.mk _ (AlgebraOf.eval (σ := σ) o (fun i => (a i).out))

def quotientHom (c : Congruence σ A) : Hom σ A (Quotient c.coordinateSetoid) where
  toFun := Quotient.mk _
  preserves o a := by
    symm
    apply Quotient.sound
    exact c.compatible o _ _ (fun i => Quotient.mk_out (s := c.coordinateSetoid) (a i))

@[simp] theorem quotientHom_eq_iff (c : Congruence σ A) (x y : A) :
    c.quotientHom.toFun x = c.quotientHom.toFun y ↔ c.Rel x y := Quotient.eq

theorem quotientHom_surjective (c : Congruence σ A) :
    Function.Surjective c.quotientHom.toFun :=
  fun y => ⟨y.out,Quotient.out_eq y⟩

/-- The actual quotient has the abelian term condition whenever the
original congruence satisfies the term condition modulo itself. -/
theorem quotient_termAbelian (c : Congruence σ A) (hc : c.TermAbelianModulo) :
    TermAbelian σ (Quotient c.coordinateSetoid) := by
  intro m n t x x' y y' h
  let q := c.quotientHom
  have read (a : Fin m → Quotient c.coordinateSetoid) (b : Fin n → Quotient c.coordinateSetoid) :
      q.toFun (t.eval (Sum.elim (fun i => (a i).out) (fun i => (b i).out))) =
        t.eval (Sum.elim a b) :=
    (Term.eval_hom q t (Sum.elim (fun i => (a i).out) (fun i => (b i).out))).trans
      (congrArg (fun p : Fin m ⊕ Fin n → Quotient c.coordinateSetoid => t.eval p)
        (funext (fun i => by
          cases i with
          | inl i => exact Quotient.out_eq (a i)
          | inr i => exact Quotient.out_eq (b i))))
  have e := (read x y).trans (h.trans (read x y').symm)
  have hmod := (quotientHom_eq_iff c _ _).mp e
  have k := hc t (fun i => (x i).out) (fun i => (x' i).out)
    (fun i => (y i).out) (fun i => (y' i).out) hmod
  exact (read x' y).symm.trans (((quotientHom_eq_iff c _ _).mpr k).trans (read x' y'))

theorem totalCommutator_quotient_abelian :
    TermAbelian σ (Quotient (totalCommutator (σ := σ) (A := A)).coordinateSetoid) :=
  quotient_termAbelian _ totalCommutator_term_condition

end
end InvariantsUniversality.ResidualDetector.Congruence

#print axioms InvariantsUniversality.ResidualDetector.Congruence.quotientHom_eq_iff
#print axioms InvariantsUniversality.ResidualDetector.Congruence.totalCommutator_quotient_abelian
