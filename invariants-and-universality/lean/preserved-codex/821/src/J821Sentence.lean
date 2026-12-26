import J821Certificate
import IU823Strategies
open IU16410 IU823FO
noncomputable section
namespace IU821FO.Uniform
universe u
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/- Each body has just slot 0 available. Both are built by interpretation
before using the mathematical implication. The public finite-graph
strategy interpretation is checked at the same antecedent. -/
def gameBody.{v} : Formula := Classical.choose gameFormula.{v}
def relationBody.{v} : Formula := Classical.choose relationFormula.{v}
def sentence.{v} : Formula := .imp (.all gameBody.{v}) (.all relationBody.{v})

theorem sentence_closed : Scoped 0 sentence.{u} :=
  ⟨(Classical.choose_spec gameFormula.{u}).1,(Classical.choose_spec relationFormula.{u}).1⟩
theorem game_body_iff (M : Model.{u}) (s : E M) (W : M.obj) :
    gameBody.{u}.holds M.mem (push W s) ↔ GameAD M W :=
  (Classical.choose_spec gameFormula.{u}).2 M (push W s)
theorem relation_body_iff (M : Model.{u}) (s : E M) (Q : M.obj) :
    relationBody.{u}.holds M.mem (push Q s) ↔
      (Typed M Q → Total M Q → MeasurePart M Q ∧ CategoryPart M Q) :=
  (Classical.choose_spec relationFormula.{u}).2 M (push Q s)
theorem games_iff (M : Model.{u}) (s : E M) :
    (Formula.all gameBody.{u}).holds M.mem s ↔ AD M :=
  forall_congr' (game_body_iff M s)
theorem raw_games_iff (M : Model.{u}) (s : E M) :
    (Formula.all gameBody.{u}).holds M.mem s ↔ RawAD M :=
  (games_iff M s).trans (raw_ad_iff M).symm
theorem claims_iff (M : Model.{u}) (s : E M) :
    (Formula.all relationBody.{u}).holds M.mem s ↔ ∀ Q, Instance821 M Q :=
  forall_congr' (relation_body_iff M s)
theorem sentence_iff (M : Model.{u}) (s : E M) :
    sentence.{u}.holds M.mem s ↔ IU821FO.Printed M :=
  imp_congr (games_iff M s) (claims_iff M s)
theorem sentence_holds (M : Model.{u}) (s : E M) :
    sentence.{u}.holds M.mem s :=
  (sentence_iff _ _).mpr (printed_local_selection_821 M)
end IU821FO.Uniform

#print axioms IU821FO.Uniform.sentence_closed
#print axioms IU821FO.Uniform.sentence_iff
#print axioms IU821FO.Uniform.sentence_holds
