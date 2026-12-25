import IUGregoryActualGammaFormulaPlacementTruth
import IUGregoryActualGammaPlacementOriginalMarked
import IUGregoryActualLiteralGammaCompleteChart
import IUGregoryActualCanonicalFormulaRepresentatives
import IUGregoryBorelHullSentenceStock

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical
universe gammaMarkedU

/-- The native Γ environment consumes an ordinary marked row
representative. This packages the original same-carrier truth iff
from a complete literal placement, without a new truth predicate. -/
noncomputable def ActualGammaFormulaPlacement.toActualMarkedFormulaRead
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n x : ℕ}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary)
    {p : Formula n} (place : ActualGammaFormulaPlacement (E:=E) nums n 0 p x) :
    ActualMarkedFormulaRead.{gammaMarkedU} (E:=E) nums B p where
  root := x
  typed := place.typed
  marked := place.marked_symbols parser
  truth := by
    intro D I hEq t
    have ht := place.signed_iff_realize H tags hn hb I hEq t true
    exact ht.trans ⟨fun e=>e.mp rfl,fun h=>⟨fun _=>h,fun _=>rfl⟩⟩

theorem analyticGamma_own_infinity_address (F : Set ForbiddenCylinder) :
    literalGammaAt ⟨0,analyticCommitmentSentence F⟩ [1,0]=some ⟨0,infiniteDomainSentence⟩ := by
  simp [analyticCommitmentSentence,Formula.andTwo,literalGammaAt,literalGammaChild,Option.bind]

theorem borelGamma_own_infinity_address (b : EnumerationTest) :
    literalGammaAt ⟨0,borelHullSentence b⟩ [0]=some ⟨0,infiniteDomainSentence⟩ := by
  simp [borelHullSentence,Formula.andTwo,literalGammaAt,literalGammaChild,Option.bind]

/-- First Γ input: today's actual sentence and Infinity are entered
on the same checked chart. The printed Infinity is its literal
descendant, not a separately postulated named formula. -/
theorem actual_analyticGamma_chart_supplies_marked_sigma_and_infinity
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary)
    (F : Set ForbiddenCylinder) (chart : List ℕ→ℕ)
    (checked : ExactLiteralGammaRawAddressChart (E:=E) nums
      ⟨0,analyticCommitmentSentence F⟩ chart) :
    ∃ (sigma : ActualMarkedFormulaRead.{gammaMarkedU} (E:=E) nums B (analyticCommitmentSentence F))
      (inf : ActualMarkedFormulaRead.{gammaMarkedU} (E:=E) nums B infiniteDomainSentence),
      sigma.root=chart [] ∧ inf.root=chart [1,0] := by
  have p : ActualGammaFormulaPlacement (E:=E) nums 0 0 (analyticCommitmentSentence F) (chart []) :=
    checked.actualPlacement _ rfl [] rfl
  have q : ActualGammaFormulaPlacement (E:=E) nums 0 0 infiniteDomainSentence (chart [1,0]) :=
    checked.actualPlacement _ rfl _ (analyticGamma_own_infinity_address F)
  exact ⟨p.toActualMarkedFormulaRead H parser tags hn hb,
    q.toActualMarkedFormulaRead H parser tags hn hb,rfl,rfl⟩

/-- Second Γ input: the actual reflected Borel sentence has its own
different Infinity path, still on exactly its original literal
chart and original model carrier. -/
theorem actual_borelGamma_chart_supplies_marked_sigma_and_infinity
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary)
    (b : EnumerationTest) (chart : List ℕ→ℕ)
    (checked : ExactLiteralGammaRawAddressChart (E:=E) nums ⟨0,borelHullSentence b⟩ chart) :
    ∃ (sigma : ActualMarkedFormulaRead.{gammaMarkedU} (E:=E) nums B (borelHullSentence b))
      (inf : ActualMarkedFormulaRead.{gammaMarkedU} (E:=E) nums B infiniteDomainSentence),
      sigma.root=chart [] ∧ inf.root=chart [0] := by
  have p : ActualGammaFormulaPlacement (E:=E) nums 0 0 (borelHullSentence b) (chart []) :=
    checked.actualPlacement _ rfl [] rfl
  have q : ActualGammaFormulaPlacement (E:=E) nums 0 0 infiniteDomainSentence (chart [0]) :=
    checked.actualPlacement _ rfl _ (borelGamma_own_infinity_address b)
  exact ⟨p.toActualMarkedFormulaRead H parser tags hn hb,
    q.toActualMarkedFormulaRead H parser tags hn hb,rfl,rfl⟩

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.actual_analyticGamma_chart_supplies_marked_sigma_and_infinity
#print axioms InvariantsUniversality.GregoryFragment.actual_borelGamma_chart_supplies_marked_sigma_and_infinity
