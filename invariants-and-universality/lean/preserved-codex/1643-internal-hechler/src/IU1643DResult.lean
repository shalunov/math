import IU1643DPair

/-! Corollary 16.4.3, lines 3661–3695 of the frozen source.
The infinite-cardinal clauses retain their original universe. The
model-pair construction uses ambient GCH in universe zero. -/

namespace InvariantsUniversality.FixedMoving
open Cardinal Order InvariantsUniversality.MissingColors
open InvariantsUniversality.Chapter1 InvariantsUniversality.Chapter18
open Iteration Decoder
open scoped Cardinal
universe u

/-- Preserve exactly the earlier printed statement and its two
syntactic negations. The countable witness is used only in the
all-infinite comparison. -/
def Printed1643 : Prop :=
    (¬ FOL.Proof FOL.ZFC (FOL.comparison false)) ∧
    (¬ FOL.Proof FOL.ZFC (FOL.comparison true)) ∧
    (∀ k : Cardinal.{u}, k.IsSingular →
      succ k.ord.cof < k ∧ RadiusObstruction k ∧ ¬ Sierpinski (Label k) ∧
      ∀ (J : Type u) (D : J → Label k × Label k → Label k),
        ListCovers (Label (succ k.ord.cof)) (Label (succ k.ord.cof)) D → k < #J) ∧
    (Komega.{u}.IsStrongLimit →
      (EndTableUniversal Komega.{u} ℵ₁ ↔ ℵ₁ < Cardinal.lift.{u} printedBoundingNumber) ∧
      (ℵ₁ < Cardinal.lift.{u} printedBoundingNumber → RectangleSize Komega.{u} 1) ∧
      (Cardinal.lift.{u} printedBoundingNumber ≤ ℵ₁ →
        RectangleSize Komega.{u} (2 ^ Komega.{u}))) ∧
    ((¬ ∀ k : Cardinal.{u}, ℵ₀ ≤ k → CommonSierpinski (Label k) → ModelUniversal (Label k)) ∧
      (¬ ∀ k : Cardinal.{u}, ℵ₀ ≤ k → ModelUniversal (Label k) → CommonSierpinski (Label k)) ∧
      (∀ k : Cardinal.{u}, ℵ₀ ≤ k → k ^ ℵ₀ = k →
        CommonSierpinski (Label k) → ModelUniversal (Label k)))

/-- Additional uncountable reading of the comparison. -/
def Uncountable1643 : Prop :=
  (¬ FOL.Proof FOL.ZFC (FOL.uncountableComparison true)) ∧
  ((ℵ₁ : Cardinal.{0}) < 𝔠 → Sierpinski (Label (ℵ₁ : Cardinal.{0})) →
    ¬ FOL.Proof FOL.ZFC (FOL.uncountableComparison false))

/-- The decoder interpretation in both structures needs no assumption
about the truth of the ZFC schemes in the generic extension. -/
theorem fixed_and_moving_outputs_same_models :
    Printed1643.{u} ∧ Uncountable1643 ∧
    (∀ a : GCH, Certified (chosen a)) :=
  ⟨fixed_and_moving_outputs_syntax.{u},⟨FOL.no_uncountable_moving_to_fixed,
    FOL.lmsw_nonprovability⟩,chosen_certified⟩

/-- Conditional final head for the two models of ZFC, at the very
filter chosen by the decoder construction. -/
theorem fixed_and_moving_outputs_zfc (a : GCH) (z : ExtensionZFC (chosen a).h) :
    Printed1643.{u} ∧ Uncountable1643 ∧
    (let h := (chosen a).h
     Certified (chosen a) ∧ Model (world h) FOL.ZFC ∧ Model (extensionM h) FOL.ZFC ∧
       Negative h ∧ Positive h) :=
  ⟨fixed_and_moving_outputs_same_models.{u}.1,
    fixed_and_moving_outputs_same_models.{u}.2.1,two_zfc_models a z⟩

end InvariantsUniversality.FixedMoving
