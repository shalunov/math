import IU13BNativeRule5SelectedDcp
import IU13BNativeRule6Claim65

/-!
The predicates from the checked B1 sources GStarLiteralRawEdge,
GStarCodedIIMove and GStarPhaseA below have a separate namespace
so this module can be checked with just InternalMaps16410. Their
bodies are verbatim. The bridge to the original constants is separate.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5
variable {M : ZFCModel.{0}}

def RoundFields (M : ZFCModel.{0}) (p n l k t u w x s : M.obj) : Prop :=
  ∃ a b c d e f, a = M.ordered x s ∧ b = M.ordered w a ∧ c = M.ordered u b ∧
    d = M.ordered t c ∧ e = M.ordered k d ∧ f = M.ordered l e ∧ p = M.ordered n f

def CodedGStarPred (M : ZFCModel.{0}) (ω k j t old : M.obj) : Prop :=
  M.mem j ω ∧ k = M.succ j ∧ M.Map old j ω ∧
    ∀ i a, M.mem i j → M.atPair old i a → M.atPair t i a

def CodedGStarNonroot (M : ZFCModel.{0})
    (ω n l k t u lens words subtypes exceeds : M.obj) : Prop :=
  M.mem l n ∧ ∃ j s w,
    M.atPair lens l j ∧ M.atPair words l s ∧ M.atPair subtypes l w ∧
    CodedGStarPred M ω k j t s ∧ M.atPair exceeds u w

def CodedGStarII (M : ZFCModel.{0})
    (ω zero X Types Arity Domain Elastic Roots Exceeds Payload Marks
      n l k t u s rankX prevU lens words subtypes xs : M.obj) : Prop :=
  M.mem n ω ∧ M.mem k ω ∧ M.Map t k ω ∧ M.mem u Types ∧
  M.atPair Arity u (M.succ (M.succ k)) ∧ M.mem u Elastic ∧ M.Map xs n X ∧ M.Map s k X ∧
  (∀ i, M.mem i k → M.mem i n ∧ ∀ a, M.atPair s i a → M.atPair xs i a) ∧
  (∃ row key c, M.atPair Payload u row ∧ key = M.ordered s t ∧
      M.atPair Marks key c ∧ M.mem c row) ∧
  (∃ d, M.atPair Domain u d ∧ ((n = zero ∧ M.mem rankX d) ∨
    (n ≠ zero ∧ ∃ d', M.atPair Domain prevU d' ∧ M.mem d' d))) ∧
  ((k = zero ∧ M.mem u Roots) ∨
   (k ≠ zero ∧ CodedGStarNonroot M ω n l k t u lens words subtypes Exceeds))

def CodedHistoryII (M : ZFCModel.{0})
    (ω zero X Types Arity Domain Elastic Roots Exceeds Payload Marks Ranked
      Length Prev Lens Words Subtypes Inputs rankX h y : M.obj) : Prop :=
  ∃ pkt n l k t u w x s pair prev lens words subtypes xs,
    M.atPair Ranked h pkt ∧ RoundFields M pkt n l k t u w x s ∧
    M.atPair Length h n ∧ M.atPair Prev h prev ∧ M.atPair Lens h lens ∧
    M.atPair Words h words ∧ M.atPair Subtypes h subtypes ∧ M.atPair Inputs h xs ∧
    pair = M.ordered t u ∧ y = M.ordered l pair ∧
    CodedGStarII M ω zero X Types Arity Domain Elastic Roots Exceeds Payload Marks
      n l k t u s rankX prev lens words subtypes xs

/-- Separation over precisely the history and triple stocks. -/
theorem original_phase_table (M : ZFCModel.{0})
    (H Moves X types arity domain elastic root exceeds Payload Marks Ranked
      Length Prev Lens Words Subtypes Inputs rankX : M.obj) :
    ∃ A, M.Rel H Moves A (CodedHistoryII M M.omega M.empty X types arity domain elastic
      root exceeds Payload Marks Ranked Length Prev Lens Words Subtypes Inputs rankX) := by
  obtain ⟨A,a⟩ := M.relate H Moves
    (push M.omega (push M.empty (push X (push types (push arity (push domain (push elastic (push root (push exceeds (push Payload (push Marks (push Ranked (push Length (push Prev (push Lens (push Words (push Subtypes (push Inputs (M.env rankX)))))))))))))))))))
    (fun q => CodedHistoryII M (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (q 9) (q 10) (q 11) (q 12) (q 13) (q 14) (q 15) (q 16) (q 17) (q 18) (q 19) (q 20) (q 0) (q 1))
    (by
      unfold CodedHistoryII CodedGStarII CodedGStarNonroot CodedGStarPred RoundFields
      conv in (M.atPair _ _ (M.succ (M.succ _))) =>
        rw [show ∀ A u k, M.atPair A u (M.succ (M.succ k)) ↔
          (∃ p q, p = M.succ k ∧ q = M.succ p ∧ M.atPair A u q) from
            fun A u k => ⟨fun h => ⟨_, _, rfl, rfl, h⟩, by rintro ⟨_, _, rfl, rfl, h⟩; exact h⟩]
      sets16410)
  change M.Rel H Moves A (CodedHistoryII M M.omega M.empty X types arity
    domain elastic root exceeds Payload Marks Ranked
    Length Prev Lens Words Subtypes Inputs rankX) at a
  exact ⟨A,a⟩

end IU13B1.RankClock.Rule5
