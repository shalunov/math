import IUOrdinal
import IUFragment

/-!
# Two fixed instances of Separation for the ordinal argument

All parameters of the tests, including the carrier, the order and the
comparison table, are bound variables of the membership language. The
second sentence allows any separating bound, instantiated below at a × ω.
-/

set_option autoImplicit false

namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies

private def testCode (c o τ x i p : Tm) : Fm :=
  Eb c fun r => pack p r ∊ₘ o ∧ₘ E fun f => validGraph c f ∧ₘ
    E fun w => pack (pack x i) w ∊ₘ f ∧ₘ forcesMem c o r w τ

private def otherCode (c o a τ x i p : Tm) : Fm :=
  Eb a fun y => negation (y ≐ₘ x) ∧ₘ testCode c o τ y i p

private def clearCode (c o a τ x i p : Tm) : Fm :=
  Ab c fun q => pack q p ∊ₘ o ⟹ₘ negation (otherCode c o a τ x i q)

private def decisionSentence : Formula :=
  (A fun c => A fun o => A fun a => A fun τ => A fun x => A fun i =>
    separate c fun p => otherCode c o a τ x i p ∨ₘ clearCode c o a τ x i p) 0

private def entrySentence : Formula :=
  (A fun c => A fun o => A fun w => A fun d => A fun a => A fun τ => A fun s =>
    separate s fun z =>
      Eb a fun x => Eb w fun m => z ≐ₘ pack x m ∧ₘ Eb w fun i => Eb c fun p =>
        pack (pack p i) m ∊ₘ d ∧ₘ testCode c o τ x i p ∧ₘ clearCode c o a τ x i p) 0

def decisionSentences : List Formula := [decisionSentence, entrySentence]

theorem decisionClosed (s : Formula) (hs : s ∈ decisionSentences) : s.Scoped 0 := by
  simp only [decisionSentences, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide

variable {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ decisionSentences, s.Realize M []) {C O : ZFSet.{0}}
    (hc : C ∈ M) (ho : O ∈ M)

include P hM h hc ho

theorem decision_of_sentences :
    ∀ a ∈ M, ∀ τ ∈ M, ∀ x ∈ M, ∀ i ∈ M,
      DecisionFormula.Separate M C (RandomOrdinal.Formula.decision M C O a τ x i) := by
  have hs : decisionSentence ∈ decisionSentences := .head _
  have hd := (realize_iff P (hM.base P) _ (decisionClosed _ hs)).mp (h _ hs)
  exact hd C hc O ho

theorem entry_of_sentences (hw : ZFSet.omega ∈ M) :
    ∀ D ∈ M, ∀ a ∈ M, ∀ τ ∈ M,
      DecisionFormula.Separate M (ZFSet.prod a ZFSet.omega)
        (RandomOrdinal.Formula.entry M C O ZFSet.omega D a τ) := by
  have hs : entrySentence ∈ decisionSentences := .tail _ (.head _)
  have he := (realize_iff P (hM.base P) _ (decisionClosed _ hs)).mp (h _ hs)
  intro D hD a ha τ hτ
  exact he C hc O ho ZFSet.omega hw D hD a ha τ hτ _ ((hM.checkFragment P).prod ha hw)

end IU1082.Conventional
