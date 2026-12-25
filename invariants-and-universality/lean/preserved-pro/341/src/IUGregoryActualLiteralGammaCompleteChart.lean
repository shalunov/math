import IUGregoryActualLiteralGammaLocalGrammar
import IUGregoryActualGammaFormulaPlacement
import IUGregoryAnalyticCommitmentSentence

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

/-- One physical raw frame per live literal address. Conjunctions
require the whole raw membership cover, not a test of selected
samples of their children. -/
def LiteralGammaLocalRawFrame {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ)
    (chart : List ℕ→ℕ) (w : List ℕ) : {n : ℕ}→Formula n→Prop
  | _,.equal i j=>TypedRawAtomTape (E:=E) nums (chart w) (nums 0) (nums 0) ![i,j]
  | _,.relation l e=>TypedRawAtomTape (E:=E) nums (chart w) (nums 0) (nums (l+1)) e
  | _,.neg _=>ModelsSetPair (rawMem E) (chart w) (nums 1) (chart (w++[0]))
  | _,.existsOne _=>ModelsSetPair (rawMem E) (chart w) (nums 2) (chart (w++[0]))
  | _,.conjunction _=>∃ c,ModelsSetPair (rawMem E) (chart w) (nums 3) c ∧
      ∀ y,rawMem E y c↔∃ i,chart (w++[i])=y

def ExactLiteralGammaRawAddressChart {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ)
    (root : PackedLiteralGammaFormula) (chart : List ℕ→ℕ) : Prop :=
  ∀ (w : List ℕ) {n : ℕ} (p : Formula n),
    literalGammaAt root w=some ⟨n,p⟩ → LiteralGammaLocalRawFrame (E:=E) nums chart w p

/-- At a checked address, local raw entries compose along the
actual original syntax and give the typed placement at the
specified binder depth. This is not a chart-existence assertion. -/
theorem ExactLiteralGammaRawAddressChart.actualPlacement
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {root : PackedLiteralGammaFormula}
    {chart : List ℕ→ℕ} (H : ExactLiteralGammaRawAddressChart (E:=E) nums root chart)
    {n : ℕ} (p : Formula n) :
    ∀ {base d : ℕ} (width : base+d=n) (w : List ℕ),
      literalGammaAt root w=some ⟨n,p⟩ →
        ActualGammaFormulaPlacement (E:=E) nums base d (width.symm ▸ p) (chart w) := by
  induction p with
  | @equal n i j =>
    intro base d width w hw
    cases width
    exact .equality (H w (.equal i j) hw)
  | @relation n ar l e =>
    intro base d width w hw
    cases width
    exact .relation (H w (.relation l e) hw)
  | @neg n p ih =>
    intro base d width w hw
    cases width
    have child : literalGammaAt root (w++[0])=some ⟨base+d,p⟩ := by
      simpa [literalGammaChild] using
        literalGammaAt_snoc root ⟨base+d,.neg p⟩ w 0 hw
    exact .negation (H w (.neg p) hw) (ih rfl _ child)
  | @existsOne n p ih =>
    intro base d width w hw
    cases width
    have child : literalGammaAt root (w++[0])=some ⟨base+d+1,p⟩ := by
      simpa [literalGammaChild] using
        literalGammaAt_snoc root ⟨base+d,.existsOne p⟩ w 0 hw
    exact .existential (H w (.existsOne p) hw) (ih (base:=base) (d:=d+1) rfl _ child)
  | @conjunction n fs ih =>
    intro base d width w hw
    cases width
    obtain ⟨c,pair,whole⟩ := H w (.conjunction fs) hw
    refine .conjunction (fun i=>chart (w++[i])) pair whole ?_
    intro i
    have child : literalGammaAt root (w++[i])=some ⟨base+d,fs i⟩ :=
      literalGammaAt_snoc root ⟨base+d,.conjunction fs⟩ w i hw
    exact ih i rfl _ child

/-- Scope of the exact literal σ chart: actual root occurrence in
the well-founded part and exact original truth at the unchanged
model carrier. A Borel certificate must still provide this real
finite-address chart and its complete local member tests. -/
theorem actual_analyticGamma_complete_chart_sound
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (F : Set ForbiddenCylinder) (chart : List ℕ→ℕ)
    (checked : ExactLiteralGammaRawAddressChart (E:=E) nums
      ⟨0,analyticCommitmentSentence F⟩ chart) :
    ∃ root : WFPart (rawMem E),root.val=chart [] ∧
      ActualGammaFormulaPlacement (E:=E) nums 0 0 (analyticCommitmentSentence F) root.val := by
  have p : ActualGammaFormulaPlacement (E:=E) nums 0 0 (analyticCommitmentSentence F) (chart []) :=
    checked.actualPlacement (analyticCommitmentSentence F) rfl [] rfl
  exact ⟨⟨chart [],p.accessible H⟩,rfl,p⟩

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.ExactLiteralGammaRawAddressChart.actualPlacement
#print axioms InvariantsUniversality.GregoryFragment.actual_analyticGamma_complete_chart_sound
