import IUYuRawConeABI8114
import ConeGame8111

open Descriptive GaleStewartGame
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
  (actualDegreeSetoid ActualDegrees actualDegree)
open InvariantsUniversality.Chapter8.ConeGame8111 (Run board Follows x z ban)

namespace InvariantsUniversality.Chapter8.YuRawCone8114

variable (A : RawFamily) (hinv : SaturatedFor actualDegreeSetoid A)

def family : ConeGame8111.Family :=
  fun d => Quotient.lift (s := actualDegreeSetoid) A hinv (show ActualDegrees from d)

theorem family_actualDegree (u : Tape) : family A hinv (actualDegree u) = A u := rfl

theorem incidence_eq :
    {p : Tape × Tape | p.2 ∈ family A hinv (actualDegree p.1)} = Incidence A := by
  ext p
  exact Iff.rfl

theorem family_borel (h : BorelCountable A) :
    MeasurableSet {p : Tape × Tape | p.2 ∈ family A hinv (actualDegree p.1)} := by
  rw [incidence_eq]
  exact h.1

theorem family_countable (h : BorelCountable A) (u : Tape) :
    (family A hinv (actualDegree u)).Countable := by
  rw [family_actualDegree]
  exact h.2 u

theorem success_iff_raw (r : Run) :
    ConeGame8111.success (family A hinv) r ↔
      rawSuccess A (x r) (z r) (fun n => (ban r n).carrier) := Iff.rfl

include hinv in
theorem raw_determined (h : BorelCountable A) (q η : ℚ) :
    (∃ S : Strategy (board q η) .one, ∀ r : Tree.body (board q η), Follows S r →
      rawSuccess A (x r.val) (z r.val) (fun n => (ban r.val n).carrier)) ∨
    (∃ S : Strategy (board q η) .zero, ∀ r : Tree.body (board q η), Follows S r →
      ¬ rawSuccess A (x r.val) (z r.val) (fun n => (ban r.val n).carrier)) := by
  rcases ConeGame8111.determined (A := family A hinv)
      (family_borel A hinv h) (family_countable A hinv h) q η with ⟨S, hS⟩ | ⟨S, hS⟩
  · exact Or.inl ⟨S, fun r hr => (success_iff_raw A hinv r.val).mp (hS r hr)⟩
  · exact Or.inr ⟨S, fun r hr hy => hS r hr ((success_iff_raw A hinv r.val).mpr hy)⟩

end InvariantsUniversality.Chapter8.YuRawCone8114
