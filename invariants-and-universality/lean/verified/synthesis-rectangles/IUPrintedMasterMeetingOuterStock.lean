import IUPrintedActualMasterNonbitSelectStock
import IUPrintedPairReverseAndOuterStock
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false

theorem residual_contains_denseOpen_tests {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {C : Set X} (hC : C∈residual X) :
    ∃ O : ℕ→Set X,(∀ n,IsOpen (O n)) ∧ (∀ n,Dense (O n)) ∧
      ∀ x,(∀ n,x∈O n)→x∈C := by
  obtain ⟨G,hSG,hG,hD⟩ := mem_residual.mp hC
  obtain ⟨O,hO,e⟩ := hG.eq_iInter_nat
  have hg (n : ℕ) : G⊆O n := by
    rw [e]
    exact iInter_subset _ n
  exact ⟨O,hO,fun n=>hD.mono (hg n),fun x hx=>hSG (e.symm ▸ mem_iInter.mpr hx)⟩

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

def AdjacentMeeting (p : U.ActualAmalgam S k) (T : U.ThreeViewBottomTests S k) (l : Bool) : Prop :=
  ∃ d : (U.endpointPair l).ExactPairChart S k,
  ∃ e : Bool→RawReindexing (printedDiagramSpec S),
    (∀ n,d∈T.adjacent l n) ∧
      ∀ b,(e b).map ((U.endpointPair l).exactChartDiagram S k b (actualAmalgamAdjacent p l))=
        (U.endpointPair l).exactChartDiagram S k b d

def EndpointMeeting (p : U.ActualAmalgam S k) (T : U.ThreeViewBottomTests S k) : Prop :=
  ∃ d : IndependentPairData (printedDiagramSpec S) k.1,
  ∃ e : Bool→RawReindexing (printedDiagramSpec S),
    (∀ n,d∈T.endpoint n) ∧
    (e false).map (independentEndpointView p).left=d.left ∧
    (e true).map (independentEndpointView p).right=d.right

/-- The exact outer use of legal finite dispatch: choose one actual
master table passing the three target bottom-section tests together
with the same fixed residual geometric bank, then move the three
views separately. No pair projection is asserted open. -/
theorem reindexesAllResidualTests_from_master_matching [Countable (Rank a)]
    (gap : PrintedWidthTwo (L:=L) a)
    (G : Set (ActualMasterBank U S k)) (hG : G∈residual _)
    (matchAdjacent : ∀ (T : U.ThreeViewBottomTests S k) (A : ActualMasterBank U S k)
      (B : U.ActualNonbitBank S k gap T),
        A∈G→T.admitsReshuffles U S k B.bottom→
        A.readFields.actualAmalgam=B.amalgam U S k gap A.readFields.bits→
        ∀ l,AdjacentMeeting A.readFields.actualAmalgam T l)
    (matchEndpoints : ∀ (T : U.ThreeViewBottomTests S k) (A : ActualMasterBank U S k)
      (B : U.ActualNonbitBank S k gap T),
        A∈G→T.admitsReshuffles U S k B.bottom→
        A.readFields.actualAmalgam=B.amalgam U S k gap A.readFields.bits→
        EndpointMeeting A.readFields.actualAmalgam T) :
    U.ReindexesAllResidualTests S k := by
  intro L R C hL hR hC
  letI := U.leftPair.exactPairChart_polish S k
  letI := U.rightPair.exactPairChart_polish S k
  letI : PolishSpace (RawPrefix (printedDiagramSpec S) k.1) := rawPrefixPolish _ _
  letI : PolishSpace (RawSuffix (printedDiagramSpec S) k.1) := rawSuffixPolish _ _
  letI : PolishSpace (IndependentPairData (printedDiagramSpec S) k.1) :=
    inferInstanceAs (PolishSpace (RawPrefix _ _ × RawSuffix _ _ × RawSuffix _ _))
  obtain ⟨L',lOpen,lDense,lSub⟩ := residual_contains_denseOpen_tests hL
  obtain ⟨R',rOpen,rDense,rSub⟩ := residual_contains_denseOpen_tests hR
  obtain ⟨C',cOpen,cDense,cSub⟩ := residual_contains_denseOpen_tests hC
  let T : U.ThreeViewBottomTests S k :=
    ⟨fun l=>Bool.rec (motive:=fun l=>ℕ→Set ((U.endpointPair l).ExactPairChart S k)) L' R' l,
      C',fun l=>by cases l; exact lOpen; exact rOpen,
      fun l=>by cases l; exact lDense; exact rDense,cOpen,cDense⟩
  obtain ⟨A,hA,B,hT,hAB⟩ := exists_actualMaster_and_nonbit gap T G hG
  obtain ⟨d,l,hd,hl⟩ := matchAdjacent T A B hA hT hAB false
  obtain ⟨e,r,he,hr⟩ := matchAdjacent T A B hA hT hAB true
  obtain ⟨f,t,hf,ht₀,ht₁⟩ := matchEndpoints T A B hA hT hAB
  exact ⟨A.readFields.actualAmalgam,d,lSub d hd,e,rSub e he,f,cSub f hf,l,r,t,hl,hr,ht₀,ht₁⟩

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.reindexesAllResidualTests_from_master_matching