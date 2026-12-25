import IUGregoryActualGammaNativeSelectedGraph
import IUGregoryActualAnalyticLiteralAddressDigit
import IUGregoryAnalyticCommitmentSentence
import IUGregoryActualLiteralGammaPairAccessibility

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical
universe gammaLiteralWellFounded

theorem ModelsGammaNumeralPartialGraph.gammaLiteral_accessible
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega graph : ℕ} {f : ℕ→Option ℕ}
    (H : OmegaStandard E nums omega)
    (g : ModelsGammaNumeralPartialGraph (rawMem E) nums graph f) :
    Acc (rawMem E) graph := by
  refine .intro _ ?_
  intro row hr
  obtain ⟨i,a,_in,hrow⟩ := (g row).mp hr
  exact hrow.gammaLiteral_accessible_of_components
    (H.nat_accessible i) (H.nat_accessible a)

/-- `memNonNumeral` is ruled out by the real all-members check, not
by agreement on already recognized numerals. The Ω-standard
parameters, actual partial command graphs and resulting address
graph all lie in the well-founded part even if the ambient raw
structure has unrelated ill-founded members. -/
theorem OmegaStandard.actual_literalGammaAddressGraph_from_native_parameters
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega bank fixed pick yes no : ℕ}
    (H : OmegaStandard E nums omega)
    (bankOnly : ∀ b,rawMem E b bank→∃ i,b=nums i)
    (pair : ∀ x y,∃ p,ModelsSetPair (rawMem E) p x y)
    (union : HasInternalUnion (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (T : ℕ→LiteralGammaAddressCommand) (F : Set ForbiddenCylinder)
    (tables : ExactGammaNumeralAddressParameters (rawMem E) nums e onto T F bank fixed pick yes no) :
    ∃ out : WFPart (rawMem E),
      ModelsIndexGraph (rawMem E) nums (fun i=>nums ((T i).eval F)) out.val := by
  have hbank : Acc (rawMem E) bank := by
    refine .intro _ ?_
    intro z hz
    obtain ⟨j,rfl⟩ := bankOnly z hz
    exact H.nat_accessible j
  exact OmegaStandard.actual_literalGammaAddressGraph_in_WFPart
    ⟨omega,H.omega_accessible⟩ ⟨bank,hbank⟩
    ⟨fixed,ModelsGammaNumeralPartialGraph.gammaLiteral_accessible H tables.fixedExact⟩
    ⟨pick,ModelsGammaNumeralPartialGraph.gammaLiteral_accessible H tables.pickExact⟩
    ⟨yes,ModelsGammaNumeralPartialGraph.gammaLiteral_accessible H tables.yesExact⟩
    ⟨no,ModelsGammaNumeralPartialGraph.gammaLiteral_accessible H tables.noExact⟩
    H pair union sep e onto T F tables

noncomputable def gammaLiteralCommandByNumber
    (T : List ℕ→LiteralGammaAddressCommand) (i : ℕ) : LiteralGammaAddressCommand :=
  T ((Encodable.decode (α:=List ℕ) i).getD [])

/-- Exact capture of the checked literal syntax digit of σ at each
actual finite address. This endpoint produces the raw numeral-coded
address graph in A, not a supplied graph or an asserted internal
Borel function. It does not assert the later set-formula compilation
or correctness of a supplied Tarski table. -/
theorem OmegaStandard.actual_analyticCommitment_literal_address_graph_in_WFPart
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega bank fixed pick yes no : ℕ}
    (H : OmegaStandard E nums omega)
    (bankOnly : ∀ b,rawMem E b bank→∃ i,b=nums i)
    (pair : ∀ x y,∃ p,ModelsSetPair (rawMem E) p x y)
    (union : HasInternalUnion (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (T : List ℕ→LiteralGammaAddressCommand) (F : Set ForbiddenCylinder)
    (literal : ∀ w,Formula.addressDigit w (analyticCommitmentSentence F)=(T w).eval F)
    (tables : ExactGammaNumeralAddressParameters (rawMem E) nums e onto
      (gammaLiteralCommandByNumber T) F bank fixed pick yes no) :
    ∃ out : WFPart (rawMem E),ModelsIndexGraph (rawMem E) nums
      (fun k=>nums (Formula.addressDigit ((Encodable.decode (α:=List ℕ) k).getD [])
        (analyticCommitmentSentence F))) out.val ∧
      ∀ w : List ℕ,RawRunValue (rawMem E) out.val (nums (Encodable.encode w))
        (nums (Formula.addressDigit w (analyticCommitmentSentence F))) := by
  obtain ⟨out,graph⟩ :=
    H.actual_literalGammaAddressGraph_from_native_parameters bankOnly pair union sep e onto
      (gammaLiteralCommandByNumber T) F tables
  have idDigits : (fun k=>nums ((gammaLiteralCommandByNumber T k).eval F)) =
      (fun k=>nums (Formula.addressDigit ((Encodable.decode (α:=List ℕ) k).getD [])
        (analyticCommitmentSentence F))) := by
    funext k
    exact congrArg nums (literal _).symm
  rw [idDigits] at graph
  refine ⟨out,graph,?_⟩
  intro w
  simpa only [Encodable.encodek,Option.getD_some,RawRunValue] using graph.1 (Encodable.encode w)

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_literalGammaAddressGraph_from_native_parameters
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_analyticCommitment_literal_address_graph_in_WFPart
