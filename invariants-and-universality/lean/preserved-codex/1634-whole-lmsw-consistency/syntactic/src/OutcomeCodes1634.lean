import LMSWLanguage1634
import ZFCSyntax1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option maxRecDepth 5000
namespace IU1634.Syntax
open IU16410 IU16410.Hull LMSW

def arithmeticCode : Code (fun M _ => Arithmetic M) := by
  unfold Arithmetic Sets.Next Sets.Card Sets.Ordinal Sets.isTrans Sets.sub Sets.Equinum
    Sets.Map Sets.InjOn Sets.Onto Sets.atPair Sets.ordered Sets.singleton
  quote1634

def positiveCode : Code (fun M _ => positive M) := by
  unfold positive
  apply Code.both arithmeticCode
  unfold Product Square LMSW.Sigma ClosedSet agrees Sets.Map Sets.atPair Sets.ordered Sets.singleton
  quote1634

def intermediateCode : Code (fun M _ => intermediate M) := by
  unfold intermediate
  apply Code.both arithmeticCode
  unfold Product Square Borel Algebra Sets.sub Sets.Map Sets.atPair Sets.ordered Sets.singleton
  quote1634

def negativeCode : Code (fun M _ => negative M) := by
  unfold negative
  apply Code.both arithmeticCode
  unfold Obstruction Square Product Sets.sub Sets.Map Sets.atPair Sets.ordered Sets.singleton
  quote1634

def fourCode : Code (fun M _ => fourOutcome M) := by
  unfold fourOutcome Four Product quad tri Sets.Next Sets.Card Sets.Ordinal Sets.isTrans
    Sets.sub Sets.Equinum Sets.Map Sets.InjOn Sets.Onto Sets.atPair Sets.ordered Sets.singleton
  quote1634

def PrintedB : Prop :=
  Con (withSentence positiveCode.test) ∧ Con (withSentence intermediateCode.test) ∧
  Con (withSentence negativeCode.test)

theorem printed_b_iff : PrintedB ↔
    Consistent (fun M => positive M.toSets) ∧ Consistent (fun M => intermediate M.toSets) ∧
      Consistent (fun M => negative M.toSets) :=
  and_congr (con_sentence positiveCode) (and_congr (con_sentence intermediateCode)
    (con_sentence negativeCode))

theorem four_iff : Con (withSentence fourCode.test) ↔ Consistent (fun M => fourOutcome M.toSets) :=
  con_sentence fourCode

end IU1634.Syntax
