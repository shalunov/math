import IU1082Client
import IUFixedCollapse
import IUFixedFinite
import IUFixedHartogs
import IUFixedMajority
import IUFixedMatrix
import IUFixedRecursive
import IUFixedSyntax

/-!
# §10.8.2. Reading the reals of the source model

The model hypotheses are external countability, transitivity, and
satisfaction of one fixed list in the public membership language.
The source and target use exactly the same list. The choice sentence
is uniformization of a set relation. The single Collection instance
collects partial certificates for the ordinal recursion. All other
instances use ordinary Separation or functional Replacement.

The analytic calculation only needs bounded tests once the parameter
tables have been formed. The ground and extension versions of bounded
Separation are theorems of this fixed fragment.
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)

/-- The arithmetic sentences occur in the recursive block. The raw
tree block adds its six further instances without repeating them. -/
def parts1082 : List (List Formula) :=
  [baseSentences, matrixSentences, graphSentences, recursiveSentences,
   moveSentences, syntaxSentences, hartogsSentences, decisionSentences,
   nameSentences, powerSentences, tableSentences, sliceSentences, prefixSentences,
   edgeSentences, certificateSentences, densitySentences, markedSentences, Raw.extra]

def fixedZFC1082 : List Formula := parts1082.flatten

theorem fixedZFC1082_closed (s : Formula) (hs : s ∈ fixedZFC1082) : s.Scoped 0 := by
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [parts1082,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact baseClosed s hm
  · exact matrixClosed s hm
  · exact graphClosed s hm
  · exact recursiveClosed s hm
  · exact moveClosed s hm
  · exact syntaxClosed s hm
  · exact hartogsClosed s hm
  · exact decisionClosed s hm
  · exact nameClosed s hm
  · exact powerClosed s hm
  · exact tableClosed s hm
  · exact sliceClosed s hm
  · exact prefixClosed s hm
  · exact edgeClosed s hm
  · exact certificateClosed s hm
  · exact densityClosed s hm
  · exact markedClosed s hm
  · exact rawClosed s (List.mem_append.mpr (.inr hm))

def ModelsFixed (M : ZFSet.{0}) : Prop :=
  Countable (↥M) ∧ M.IsTransitive ∧ ∀ σ ∈ fixedZFC1082, σ.Realize M []

variable {N M : ZFSet.{0}}

theorem ModelsFixed.part (hM : ModelsFixed M) (l : List Formula) (hl : l ∈ parts1082) :
    ∀ σ ∈ l, σ.Realize M [] :=
  fun σ hs => hM.2.2 σ (List.mem_flatten.mpr ⟨l,hl,hs⟩)

theorem ctm_of_modelsFixed (hM : ModelsFixed M) : IU1082.CTM M := by
  have tr := hM.2.1
  have hbase := hM.part baseSentences (by simp [parts1082])
  have hmatrix := hM.part matrixSentences (by simp [parts1082])
  have hgraph := hM.part graphSentences (by simp [parts1082])
  have hrecursive := hM.part recursiveSentences (by simp [parts1082])
  have hmove := hM.part moveSentences (by simp [parts1082])
  have hsyntax := hM.part syntaxSentences (by simp [parts1082])
  have hhartogs := hM.part hartogsSentences (by simp [parts1082])
  have hdecision := hM.part decisionSentences (by simp [parts1082])
  have hname := hM.part nameSentences (by simp [parts1082])
  have hpower := hM.part powerSentences (by simp [parts1082])
  have htable := hM.part tableSentences (by simp [parts1082])
  have hslice := hM.part sliceSentences (by simp [parts1082])
  have hprefix := hM.part prefixSentences (by simp [parts1082])
  have hedge := hM.part edgeSentences (by simp [parts1082])
  have hcertificate := hM.part certificateSentences (by simp [parts1082])
  have hdensity := hM.part densitySentences (by simp [parts1082])
  have hmarked := hM.part markedSentences (by simp [parts1082])
  have hraw := hM.part Raw.extra (by simp [parts1082])
  have hp : ∀ s ∈ poolSentences, s.Realize M [] :=
    fun s hs => hrecursive s (List.mem_append.mpr (.inl hs))
  have hr : ∀ s ∈ rawSentences, s.Realize M [] :=
    fun s hs => (List.mem_append.mp hs).elim (hp s) (hraw s)
  have ground := ground_of_base hbase
  have hw := omega_of_base tr hbase
  let P := Initial.emptyOrder tr (tr.mem_trans omega_zero hw)
  obtain ⟨hc,ho,hl⟩ :=
    analytic_of_sentences P ground tr hw htable hslice hr hprefix hgraph
  have stage : RandomFragment M := {
    count := hM.1
    transitive := tr
    models := ground
    positive := hc
    order := ho
    labels := hl
    infinity := hw
    identity := identity_of_sentences P ground hgraph hw
    step := step_of_sentences P ground hgraph hw
    tag := tag_of_sentences P ground hgraph hw
    restrict := restrict_of_sentences P ground hmatrix hw
    pools := pools_of_sentences P ground hp hw
    choice := matrix_of_sentences P ground hmatrix hw }
  exact {
    toRandomFragment := stage
    symmetry := {
      syntaxGraph := syntax_of_sentences P ground hsyntax hw
      restrict := graphRestrict_of_sentences P ground hgraph
      move := fun Q => move_of_sentences Q ground hmove
      recursive := recursive_of_sentences P ground hrecursive hw
      relative := relative_of_sentences P ground hrecursive hw
      negate := negate_of_sentences P ground hgraph hw }
    omega_one := omega_one_of_sentences P ground hhartogs hw
    coding := coding_of_sentences P ground hgraph hw hp
    sepDecision := decision_of_sentences P ground hdecision hc ho
    sepEntry := entry_of_sentences P ground hdecision hc ho hw
    forcing := fun _ hG =>
      ⟨finite_of_sentences stage.forcing ground htable hname hpower hmove hp hw hG,
       collapse_of_sentences stage.forcing ground hdensity hedge hcertificate hmarked
          hp htable hname hw hpower hmove hG⟩ }

theorem new_rand_reals (hN : ModelsFixed N) (hM : ModelsFixed M) :
    IU1082.Printed (ctm_of_modelsFixed hN).random (ctm_of_modelsFixed hM).random :=
  IU1082.section_10_8_2 (ctm_of_modelsFixed hN) (ctm_of_modelsFixed hM)

/-- All reals of the source share the same event of full measure. -/
theorem source_reals_fixed (hN : ModelsFixed N) (hM : ModelsFixed M)
    (f : R N → R M)
    (hf : Weak (ctm_of_modelsFixed hN).random (ctm_of_modelsFixed hM).random f) :
    ∀ᵐ z ∂fairHaar, ∀ hz : z ∈ R N, ∀ b : Cantor, real b ∈ N →
      real b ∈ extension (ctm_of_modelsFixed hM).random.P
        ((ctm_of_modelsFixed hM).random.G (f ⟨z,hz⟩)) :=
  IU1082.source_reals (ctm_of_modelsFixed hN) (ctm_of_modelsFixed hM) f hf

theorem no_weak_reduction_fixed (hN : ModelsFixed N) (hM : ModelsFixed M)
    (b : Cantor) (hb : real b ∈ N)
    (ho : ∀ x ∈ R M, real b ∉ (ctm_of_modelsFixed hM).random.ext x) :
    ¬ ∃ f, Weak (ctm_of_modelsFixed hN).random (ctm_of_modelsFixed hM).random f :=
  IU1082.no_weak_reduction (ctm_of_modelsFixed hN) (ctm_of_modelsFixed hM) b hb ho

theorem omega_one_inequality_fixed (hN : ModelsFixed N) (hM : ModelsFixed M)
    (f : R N → R M)
    (hf : Weak (ctm_of_modelsFixed hN).random (ctm_of_modelsFixed hM).random f)
    {a b : ZFSet.{0}} (ha : FirstUncountable M a) (hb : FirstUncountable N b) :
    b ⊆ a ∧ b.rank ≤ a.rank :=
  IU1082.omega_one_inequality (ctm_of_modelsFixed hN) (ctm_of_modelsFixed hM) f hf ha hb

end IU1082.Conventional
