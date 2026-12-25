import IUGregoryActualHCHullNativeAxioms
import IUGregoryActualNativeEnvironmentFromOmegaModel
import IUGregoryNativeWFEnvironmentFromRankCodeAdapter
import IUGregoryActualPhysicalGammaNumericChartCompleteness
import IUGregoryActualNormalizedGammaMarkedChartReceipts
import IUGregoryActualGammaLiteralChartMarkedReceipts
import IUGregoryActualGammaUncountableFromMarkedPair
import IUGregoryActualUnarySubformulaRecordsStock
import IUGregoryBorelHullSentenceStock

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

namespace ActualGammaEnvironment

/-- This is the very original indexed unary record roster used by
the checked antichain consumer, not an enlarged language or an
assumed sufficient fragment. On bit tapes, the checked unary
projection is a same-assignment semantically exact read. -/
theorem marked_elementarity_of_actual_unary_roster
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} (A : ActualGammaEnvironment E nums B)
    (S T : Set Cantor)
    (h : ElementaryOn (B.originalGroundFragment A.wf nums).unaryProjection S T) :
    ∃ i : S⊆T,∀ n (p : Formula n),p∈A.P.formulas n → ∀ t : Fin n→S,
      p.realize (bitTape Subtype.val) t ↔ p.realize (bitTape Subtype.val) (oldInclusion i∘t) := by
  obtain ⟨i,hEl⟩ := (ElementaryOn_unaryProjection (B.originalGroundFragment A.wf nums) S T).mp h
  refine ⟨i,fun n p hp t=>?_⟩
  have hp' := RawBank.originalMarkedSubformulaFragment_subset_originalRecord A.wf A.parser
    A.native.basis.standard.nat_injective n hp
  rw [RawBank.originalRecordSubformulaFragment_exact] at hp'
  obtain ⟨j,rfl⟩ := hp'
  exact hEl n j t

end ActualGammaEnvironment

/-- The printed second Gregory application. The roster is fixed
after the particular Borel hull code b, and before either
proposed compared model. The literal countability premise is
used only to make those two existing actual carriers countable.
Both are infinite by this same literal σ, and its actual marked
Infinity occurrence is selected at [0]. -/
theorem fixed_borel_hull_actual_unary_roster_proper_model
    (b : EnumerationTest)
    (small : ∀ (D : Type) (R : RelationTape D),RawSatisfies R (borelHullSentence b)→Countable D) :
    ∃ P : Fragment,∀ S T : Set Cantor,
      RawSatisfies (bitTape (Subtype.val : S→Cantor)) (borelHullSentence b) →
      RawSatisfies (bitTape (Subtype.val : T→Cantor)) (borelHullSentence b) →
      ElementaryOn P S T → S≠T →
      ∃ (D : Type) (R : RelationTape D),¬Countable D ∧ RawSatisfies R (borelHullSentence b) := by
  let sigma := borelHullSentence b
  obtain ⟨H,hH,hSeed⟩ := ActualHCHull_exists ({sigma.physicalSetCode} : Set ActualHC) (by simp)
  obtain ⟨N⟩ := CountableActualHCPresentation.exists_of_hull hH
  obtain ⟨rank⟩ := N.rankEnumeration_exists
  obtain ⟨root,hRoot⟩ := N.covers (hSeed rfl)
  let C := N.code rank
  have valid := N.code_satisfies_actual_native_axioms rank
  obtain ⟨M⟩ := NormalizedActualWFPart.exists_of_standard valid.1
  obtain ⟨A⟩ := C.actual_normalized_environment_exists valid M
  have hNorm (n : ℕ) : N.physical.val (N.numAddress n)=HCUniverse.numeral n := N.numeral_read n
  obtain ⟨chart,_,checked,_⟩ :=
    N.physical.actualGamma_complete_numeric_chart_of_physical_root N.numAddress hNorm sigma hRoot
  obtain ⟨p,inf,_,_⟩ := normalizedGamma_actual_marked_receipts_from_initial_chart.{0}
    M.initial_embedding M.numeral_address M.literalGamma_covers_accessible valid.1 M.standard_normalized
    A.parser A.tags A.negTag A.binderTag sigma [0] (borelGamma_own_infinity_address b) chart checked
  refine ⟨(M.parserBank.originalGroundFragment A.wf M.nfNums).unaryProjection,?_⟩
  intro S T hs ht elem notEq
  let R : RelationTape S := bitTape (Subtype.val : S→Cantor)
  let Q : RelationTape T := bitTape (Subtype.val : T→Cantor)
  let : Countable S := small S R hs
  let : Countable T := small T Q ht
  let : Infinite S := ((borelHullSentence_exact R b).mp hs).1
  let : Infinite T := ((borelHullSentence_exact Q b).mp ht).1
  obtain ⟨inc,hEl⟩ := A.marked_elementarity_of_actual_unary_roster S T elem
  let f : S→T := oldInclusion inc
  have injective : Injective f := fun x y h=>Subtype.ext (congrArg (fun a : T => a.val) h)
  have notSurj : ¬Surjective f := by
    intro onto
    apply notEq (Subset.antisymm inc ?_)
    intro y hy
    obtain ⟨x,hx⟩ := onto ⟨y,hy⟩
    have e : x.val=y := congrArg Subtype.val hx
    exact e ▸ x.property
  exact A.uncountable_original_model_from_actual_marked_pair R Q f injective notSurj hEl sigma p inf hs

end InvariantsUniversality.GregoryFragment
