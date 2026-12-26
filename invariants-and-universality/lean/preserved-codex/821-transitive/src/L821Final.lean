import L821Domains

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

/-- Category half of §8.2.1. No first-player strategy can win on the
internal plays. The second player's responses are decoded on an internal
intersection of dense open sets, with zero as the total default. -/
theorem printed_local_selection_category_821 (M : Z) (zf : ZFModel M) (ad : AD M)
    (R : Z) (hR : R ∈ M) (_typed : Typed M R) (total : Total M R) :
    ∃ g : Tape → Tape, codedSelector M g ∧
      ∃ D : ℕ → Set Tape, openSequence M D ∧
        (∀ n, Dense (D n)) ∧
        ∀ x, realIn M x → x ∈ ⋂ n, D n → holds R x (g x) := by
  obtain ⟨side,s,hs,win⟩ := category_determined zf ad hR
  have a := IFun.strat zf hs
  cases side with
  | false => exact (no_category_I s total a win).elim
  | true =>
    refine ⟨restrictBits (answerBank M s) (bank s),
      restrict_coded zf (coded_answer a) (coded_bank a),
      bank s,coded_bank a,bank_dense s,fun x hx d => ?_⟩
    rw [restrict_eval d (answer_eval hx d)]
    exact category_II s x a win hx d

/-- Invariants and Universality, §8.2.1, local selection in transitive
membership models of ZF + AD. The domains are the ones read internally
by conull_certificate and comeager_certificate. Both selectors have
internal graphs and internal countable Borel bit codes. -/
theorem printed_local_selection_821 (M : Z) (zf : ZFModel M) (ad : AD M)
    (R : Z) (hR : R ∈ M) (typed : Typed M R) (total : Total M R) :
    LocalSelection M R :=
  ⟨printed_local_selection_measure_821 M zf ad R hR typed total,
   printed_local_selection_category_821 M zf ad R hR typed total⟩

#check @printed_local_selection_821
#print axioms printed_local_selection_category_821
#print axioms printed_local_selection_821

end IU821Internal

