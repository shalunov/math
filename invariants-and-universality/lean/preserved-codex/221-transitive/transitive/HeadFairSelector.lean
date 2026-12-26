import HeadListRelation
import L821Measure

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}

/-- The supplied §8.2.1 theorem is for a different internal strategy
format. Its two model arguments are proved here from the original
IU823 hypotheses. Neither a Borel lift nor a list is an input. -/
theorem conull_tape_lists (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) :
    ∃ b : Tape → Tape, IU821Internal.codedSelector M b ∧
      ∃ E : ℕ → Set Tape, IU821Internal.openSequence M E ∧
        (∀ n, fairHaar (E n) ≤ (2⁻¹ : ℝ≥0∞)^n) ∧
        ∀ x : R M, x.val ∉ ⋂ n, E n → ∀ z : R M,
          (∃ i, ∀ j, b x.val (Nat.pair i j) = z.val j) ↔
            Quotient.mk S z = f (draw a (splitReal e x)) := by
  obtain ⟨W,hW,typed,total,eq⟩ := complete_relation e a cnt f
  obtain ⟨b,hb,E,he,bound,test⟩ := IU821Internal.printed_local_selection_measure_821
    M (asZF Z) (asAD Z ad) W hW typed total
  refine ⟨b,hb,E,he,bound,fun x hx => ?_⟩
  let y : R M := ⟨b x.val,hb.2.1 x.val x.property⟩
  exact (complete_iff e a f x y).mp ((eq x y).mp (test x.val x.property hx))

def selectM {b : Tape → Tape} (hb : IU821Internal.codedSelector M b) (Z : TransitiveZF M) :
    MapM (reals Z) (reals Z) where
  fn r := ⟨b r.val,hb.2.1 _ r.property⟩
  coded := (graph_iff (A:=reals Z) (B:=reals Z)
    (fun r => ⟨b r.val,hb.2.1 _ r.property⟩)).mp hb.2.2.1

theorem selector_rows {e : Numbering A} {a : Samples A} {f : Output A hS}
    {b : Tape → Tape} (hb : IU821Internal.codedSelector M b)
    {x : R M} (h : ∀ z : R M, (∃ i, ∀ j, b x.val (Nat.pair i j) = z.val j) ↔
      Quotient.mk S z = f (draw a (splitReal e x))) :
    CompleteRows e a f x (selectM hb Z x) :=
  (complete_iff e a f x _).mpr h

end InternalRHead
