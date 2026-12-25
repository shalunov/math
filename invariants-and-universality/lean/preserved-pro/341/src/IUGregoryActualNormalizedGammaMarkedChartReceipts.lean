import IUGregoryNormalizedActualWFPart
import IUGregoryActualGammaPlacementInitialPull
import IUGregoryActualGammaLiteralChartMarkedReceipts
import IUGregoryActualMarkedFormulaRead

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical
universe gammaNormalizedMarked

/-- The exact initial embedding from the genuinely re-enumerated
well-founded part covers every accessible old raw address. -/
theorem NormalizedActualWFPart.literalGamma_covers_accessible
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (M : NormalizedActualWFPart E nums omega) :
    ∀ r,Acc (rawMem E) r→∃ j,M.initial_embedding.put j=r := by
  intro r hr
  let a : WFPart (rawMem E) := ⟨r,hr⟩
  exact ⟨M.address.symm a,congrArg Subtype.val (M.address.apply_symm_apply a)⟩

/-- Consumer interface for the actual normalized Γ environment.
Both original roots come from the *same* certified literal chart
and survive the exact initial inclusion. The named marked records
are produced, not assumed, and their truth is on the unchanged
external carrier. No upper-stage or saturation proof is repeated. -/
theorem normalizedGamma_actual_marked_receipts_from_initial_chart
    {E' E : ℕ→ℕ→Bool} {new old : ℕ→ℕ} {omegaNew omegaOld unary : ℕ}
    {B : RawBank} (f : RawMembershipInitialEmbedding E' E)
    (hN : ∀ i,f.put (new i)=old i)
    (coverWF : ∀ r,Acc (rawMem E) r→∃ j,f.put j=r)
    (oldOmega : OmegaStandard E old omegaOld) (newOmega : OmegaStandard E' new omegaNew)
    (parser : B.ValidDirectParser E' new (new 0) (new 1) (new 2) (new 3))
    (tags : DirectSyntaxTags (rawMem E') (new 0) unary (new 3))
    (hn : rawMem E' (new 1) unary) (hb : rawMem E' (new 2) unary)
    (p : Formula 0) (infinity : List ℕ)
    (infinityAt : literalGammaAt ⟨0,p⟩ infinity=some ⟨0,infiniteDomainSentence⟩)
    (chart : List ℕ→ℕ)
    (checked : ExactLiteralGammaRawAddressChart (E:=E) old ⟨0,p⟩ chart) :
    ∃ (s : ActualMarkedFormulaRead.{gammaNormalizedMarked} (E:=E') new B p)
      (I : ActualMarkedFormulaRead.{gammaNormalizedMarked} (E:=E') new B infiniteDomainSentence),
      f.put s.root=chart [] ∧ f.put I.root=chart infinity := by
  have pOld : ActualGammaFormulaPlacement (E:=E) old 0 0 p (chart []) :=
    checked.actualPlacement p rfl [] rfl
  have iOld : ActualGammaFormulaPlacement (E:=E) old 0 0 infiniteDomainSentence (chart infinity) :=
    checked.actualPlacement infiniteDomainSentence rfl infinity infinityAt
  obtain ⟨a,ha⟩ := coverWF _ (pOld.accessible oldOmega)
  obtain ⟨b,hbOld⟩ := coverWF _ (iOld.accessible oldOmega)
  have pNew := ActualGammaFormulaPlacement.pull_initial f hN pOld a ha
  have iNew := ActualGammaFormulaPlacement.pull_initial f hN iOld b hbOld
  exact ⟨pNew.toActualMarkedFormulaRead newOmega parser tags hn hb,
    iNew.toActualMarkedFormulaRead newOmega parser tags hn hb,ha,hbOld⟩

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.normalizedGamma_actual_marked_receipts_from_initial_chart
