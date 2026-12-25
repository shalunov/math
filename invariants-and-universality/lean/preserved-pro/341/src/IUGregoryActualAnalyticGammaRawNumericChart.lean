import IUGregoryActualGammaRawNumeralDecoder
import IUGregoryActualLiteralGammaCompleteChart
import IUGregoryAnalyticCommitmentSentence
import IUGregoryNativeRawCollectionStock
import IUGregoryNativeRawPairAndRunValueStock

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

/-- Except for finite index notation at an atom, the literal
numeric decoder reads exactly the local raw shape of the actual
source node. No checked whole code or inductive proof is assumed. -/
theorem rawGammaNumeralAddressLocalCheck_exact
    {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ) (chart : List ℕ→ℕ) (w : List ℕ)
    {n : ℕ} (p : Formula n) :
    RawGammaNumeralAddressLocalCheck (E:=E) nums chart w (Formula.syntaxNodeDigit p)↔
      LiteralGammaLocalRawFrame (E:=E) nums chart w p := by
  cases p with
  | equal i j =>
    simp only [Formula.syntaxNodeDigit,RawGammaNumeralAddressLocalCheck,Encodable.encodek,
      LiteralGammaLocalRawFrame]
    exact ⟨fun ⟨_,_,h⟩=>h,fun h=>⟨i.isLt,j.isLt,h⟩⟩
  | relation l e =>
    simp only [Formula.syntaxNodeDigit,RawGammaNumeralAddressLocalCheck,Encodable.encodek,
      LiteralGammaLocalRawFrame,List.cons_append,List.nil_append]
    constructor
    · rintro ⟨f,eq,h⟩
      have fe : f=e := by
        have cev := List.ofFn_injective eq
        funext i
        exact Fin.ext (congrFun cev i)
      exact fe ▸ h
    · intro h
      exact ⟨e,rfl,h⟩
  | neg p =>
    simp only [Formula.syntaxNodeDigit,RawGammaNumeralAddressLocalCheck,Encodable.encodek,
      LiteralGammaLocalRawFrame]
  | conjunction ps =>
    simp only [Formula.syntaxNodeDigit,RawGammaNumeralAddressLocalCheck,Encodable.encodek,
      LiteralGammaLocalRawFrame]
  | existsOne p =>
    simp only [Formula.syntaxNodeDigit,RawGammaNumeralAddressLocalCheck,Encodable.encodek,
      LiteralGammaLocalRawFrame]

theorem actual_numericGammaChart_exact_on_live_addresses
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (root : PackedLiteralGammaFormula) (chart : List ℕ→ℕ)
    (check : ∀ w,RawGammaNumeralAddressLocalCheck (E:=E) nums chart w
      (Formula.addressDigit w root.2)) :
    ExactLiteralGammaRawAddressChart (E:=E) nums root chart := by
  intro w n p atNode
  have old := check w
  rw [Formula.addressDigit_eq_literalGammaAt,atNode] at old
  exact (rawGammaNumeralAddressLocalCheck_exact nums chart w p).mp old

/-- One A-resident graph of the actual literal sigma digits and one
countable raw occurrence chart give a genuine original WF-part
root. External certification must supply and check actual chart
rows; we do not postulate correctness of the native proof system. -/
theorem actual_analyticGamma_WF_root_from_numeric_graph_and_chart
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (F : Set ForbiddenCylinder)
    (addressTape : WFPart (rawMem E)) (chart : List ℕ→ℕ)
    (codes : ∀ w : List ℕ,RawRunValue (rawMem E) addressTape.val (nums (Encodable.encode w))
      (nums (Formula.addressDigit w (analyticCommitmentSentence F))))
    (check : ∀ w k,RawRunValue (rawMem E) addressTape.val (nums (Encodable.encode w)) (nums k) →
      RawGammaNumeralAddressLocalCheck (E:=E) nums chart w k) :
    ∃ root : WFPart (rawMem E),root.val=chart [] ∧
      ActualGammaFormulaPlacement (E:=E) nums 0 0 (analyticCommitmentSentence F) root.val :=
  actual_analyticGamma_complete_chart_sound H F chart <|
    actual_numericGammaChart_exact_on_live_addresses ⟨0,analyticCommitmentSentence F⟩ chart
      (fun w=>check w _ (codes w))

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.rawGammaNumeralAddressLocalCheck_exact
#print axioms InvariantsUniversality.GregoryFragment.actual_analyticGamma_WF_root_from_numeric_graph_and_chart
