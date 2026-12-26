import IU864RawRelativeOn871
import IUYuRawConeGameAdapter8114

open Descriptive GaleStewartGame MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
  (actualDegreeSetoid ActualTuringLe actualDegree tapeNat tapeOracle)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.Chapter8.ConeGame8111 (board Follows x z ban)

namespace InvariantsUniversality.Chapter8.YuRawCone8114

theorem degree_same (u v : Tape) :
    actualDegreeSetoid.r u v ↔ actualTapeDegreeSame u v := Iff.rfl

theorem reduction_same (u v : Tape) :
    ActualTuringLe u v ↔ physicalTapeReducesTo u v := Iff.rfl

theorem oracle_same (u : Tape) :
    tapeOracle u = oracleSet (tapeNat u) ∧ tapeOracle u = {physicalTapeOracle u} :=
  ⟨rfl, rfl⟩

theorem tape_compiler (u v : Tape) : CompilesTape u v ↔ ActualTuringLe u v :=
  compilesTape_iff_actual_recursiveIn u v

theorem tape_denotation (u : Tape) (c : Expr) :
    Nat.RecursiveIn (tapeOracle u) (denote (tapeNat u) c) ∧
      ∀ i a, Evaluates (tapeNat u) c i a ↔ a ∈ denote (tapeNat u) c i :=
  ⟨denote_recursiveIn _ _, evaluates_denote _ _⟩

theorem tape_evaluator_exact (u : Tape) (g : ℕ →. ℕ) :
    Nat.RecursiveIn (tapeOracle u) g ↔
      ∃ e : ℕ, ∀ i a, Evaluates (tapeNat u) (exprAt e) i a ↔ a ∈ g i := by
  rw [(oracle_same u).1, recursiveIn_compile_exact]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨exprIndex c, by rw [exprAt_index]; exact hc⟩
  · rintro ⟨e, he⟩
    exact ⟨exprAt e, he⟩

theorem tape_test_exact (u v : Tape) :
    MartinLofRelative u v ↔
      (u, v) ∈ avoidsAllTests fairHaar actualTestLevel fairTestBudget :=
  martinLofRelative_bank_exact u v

theorem tape_test_law :
    MeasurableSet {p : Tape × Tape | MartinLofRelative p.1 p.2} ∧
      ∀ u : Tape, ∀ᵐ v ∂fairHaar, MartinLofRelative u v :=
  ⟨martinLofRelative_borel, martinLofRelative_conull⟩

def A_f (f : Tape → Tape) : RawFamily := fun u => {v | actualTapeDegreeSame (f u) v}

variable {f : Tape → Tape}

theorem A_f_borel_countable (hf : Measurable f) : BorelCountable (A_f f) := by
  have hm : Measurable (fun p : Tape × Tape => (f p.1, p.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  exact ⟨actualTapeDegreeSame_borel.preimage hm, fun u => actualTapeDegreeSame_countable (f u)⟩

variable (hinv : ∀ u v, actualDegreeSetoid.r u v → actualDegreeSetoid.r (f u) (f v))

include hinv in
theorem A_f_saturated : SaturatedFor actualDegreeSetoid (A_f f) := by
  intro u v huv
  have h := (degree_same _ _).mp (hinv u v huv)
  have eqv := actualTapeDegreeSame_equivalence
  ext y
  exact ⟨fun hy => eqv.trans (eqv.symm h) hy, fun hy => eqv.trans h hy⟩

theorem A_f_degree (u : Tape) :
    family (A_f f) (A_f_saturated hinv) (actualDegree u) =
      {v | actualTapeDegreeSame (f u) v} :=
  family_actualDegree _ _ u

include hinv in
theorem A_f_determined (hf : Measurable f) (q η : ℚ) :
    (∃ S : Strategy (board q η) .one, ∀ r : Tree.body (board q η), Follows S r →
      rawSuccess (A_f f) (x r.val) (z r.val) (fun n => (ban r.val n).carrier)) ∨
    (∃ S : Strategy (board q η) .zero, ∀ r : Tree.body (board q η), Follows S r →
      ¬ rawSuccess (A_f f) (x r.val) (z r.val) (fun n => (ban r.val n).carrier)) :=
  raw_determined (A_f f) (A_f_saturated hinv) (A_f_borel_countable hf) q η

end InvariantsUniversality.Chapter8.YuRawCone8114
