import IU4101ChartPositions

open IU4101DepthSort
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101RenderVectors IU4101PhysicalLabelWord IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101RankLabelledDemands
open IU4101UpperSemanticPlacement IU4101LookupBank IU4101TwoSortSeparation IU4101PhysicalInteger IU4101OrdinalWords
open IU4101FreshCanonicalChild IU4101PhysicalCandidate IU4101OrdinalRecordRoster IU4101PhysicalWordSemantics
open IU4101LimitEndpointPlacement IU4101CanonicalLimitPacket IU4101BottomPhysicalPlacement
open IU4101LimitFreshSlot IU4101CanonicalBottomBank IU4101BottomBoard IU4101PhysicalRecordRestriction IU4101UpperFieldRoster

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101TypedGuardTests IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords
open IU4101PhysicalFreeze IU4101CoreRequestSequence IU4101SingleMatching IU4101SingleTreeDock
open IU4101TemporaryTreeCompletion IU4101MatchingCertificate IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
open IU4101FiniteRenderBorel IU4101CircuitExtension IU4101UniformRawLeaf
open IU4101LimitRungClasses IU4101UniformRankEquations IU4101MarkerSpine IU4101LookupPoolAlignment
noncomputable section
namespace IU4101Chart
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 65000000
set_option maxRecDepth 18000

variable (s : Setting M) (h : Batch M) {D₀ d t x y : M.obj} {a b r k l n m j : N M}



variable {u z U V' : N M}

def keyPlaces (s : Setting M) (d : M.obj) (u U x : N M) :=
  key_positions s.P s.B s.C s.E d (cp u (cp U x))

theorem place (au : active s.P u) (U a j : N M) (d : M.obj) :
    (∃ k : N M, k < lo (keyPlaces s d u U a) ∧ look (keyPlaces s d u U a) k = j) ↔
      j < lo U ∧ symbolAt s.P s.B s.C s.E d u a = symbolAt s.P s.B s.C s.E d u (look U j) := by
  rw [keyPlaces,key_positions_exact]
  simp only [eqKey,lo_cp,hi_cp,au,true_and]

theorem places_inj (au : active s.P u) (test : Cross s.P s.B s.C s.E d t u U V')
    (occ : Occurs s d u U (symbolAt s.P s.B s.C s.E d u a))
    (eq : keyPlaces s d u U a = keyPlaces s t u V' b) :
    symbolAt s.P s.B s.C s.E d u a = symbolAt s.P s.B s.C s.E t u b := by
  obtain ⟨j,lt,hit⟩ := occ
  have z := (place s au U a j d).mpr ⟨lt,hit.symm⟩
  rw [eq] at z
  exact hit.symm.trans ((test.2 j lt).trans ((place s au V' b j t).mp z).2.symm)

def rowsOf (s : Setting M) (d : M.obj) (a U : N M) :=
  keptRows s.P s.T s.B s.C s.E d (withTests a U)

theorem visible_rows (au : active s.P u) (sr : sRank a = u) (rr : rRank a = z) (hit : SeenAll s d u a U) :
    lo (rowsOf s d a U) = lo (triples a) ∧ ∀ j, j < lo (triples a) →
      look (rowsOf s d a U) j = cp (keyPlaces s d u U (lo (oldTriple a j)))
        (cp (lo (hi (oldTriple a j))) (render s d u z U (hi (hi (oldTriple a j))))) := by
  subst u z
  have hpos := full_positions s au hit
  have row := kept_rows_read s.P s.T s.B s.C s.E d (withTests a U)
  refine ⟨row.1.trans hpos.1,?_⟩
  intro j lt
  rw [rowsOf,row.2 _ (hpos.1.symm ▸ lt)]
  simp only [renderTriple,entryKeyInput,entryWordInput,entryOld,IU4101PhysicalRecordRestriction.original,
    putWord,lo_cp,hi_cp,hpos.2 _ lt]
  simp only [keyPlaces,render,IU4101UpperRenderedWord.packet,oldTriple,triples,recordPart,tests,
    sRank,rRank,IU4101RenderedRestrictionWords.datum,withTests,lo_cp,hi_cp]

def parentAt (s : Setting M) (d : M.obj) (u z a U : N M) :=
  if lo (parentPart a) = 0 then cp 0 0
  else cp 1 (cp (parentLabel a) (render s d u z U (liftedParent s.P a)))

theorem fields_trial (sr : sRank a = u) (rr : rRank a = z) (d : M.obj) (U : N M) :
    restriction s.P s.T s.B s.C s.E d (withTests a U) =
      cp (integer a) (cp (parentAt s d u z a U)
        (cp (render s d u z U (main a)) (rowsOf s d a U))) := by
  subst u z
  simp only [restriction,rowsOf,parentAt,renderParent,render,IU4101UpperRenderedWord.packet,
    putWord,withTests,sRank,rRank,tests,lo_cp,hi_cp,IU4101RenderedRestrictionWords.datum,integer,
    parentPart,parentLabel,parentWord,recordPart,main,liftedParent,parentRank]
  rfl

end IU4101Chart
