import IU4101ChartVisible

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



variable {u z U V' : N M} {R : N M → N M → Prop}

structure Readback (s : Setting M) (d t : M.obj) (u z a b : N M) (R : N M → N M → Prop) : Prop where
  adj : Adj s d t u z
  left : sRank a = u ∧ rRank a = z
  right : sRank b = u ∧ rRank b = z
  rows : Samples s d t u R
  leftKeys : ∀ U V', R U V' → SeenAll s d u a U
  rightKeys : ∀ U V', R U V' → SeenAll s t u b V'
  eq : ∀ U V', R U V' → restriction s.P s.T s.B s.C s.E d (withTests a U) =
    restriction s.P s.T s.B s.C s.E t (withTests b V')

variable {s : Setting M}
theorem Readback.fields (g : Readback s d t u z a b R) (test : R U V') :
    integer a = integer b ∧ parentAt s d u z a U = parentAt s t u z b V' ∧
    render s d u z U (main a) = render s t u z V' (main b) ∧ rowsOf s d a U = rowsOf s t b V' := by
  have q := g.eq _ _ test
  rw [fields_trial s g.left.1 g.left.2,fields_trial s g.right.1 g.right.2] at q
  exact ⟨(pair_split q).1,(pair_split (pair_split q).2).1,pair_split (pair_split (pair_split q).2).2⟩

theorem Readback.count (g : Readback s d t u z a b R) : lo (triples a) = lo (triples b) := by
  obtain ⟨U,V',test⟩ := g.rows.1
  have aa := visible_rows s g.adj.au g.left.1 g.left.2 (g.leftKeys _ _ test)
  have bb := visible_rows s g.adj.au g.right.1 g.right.2 (g.rightKeys _ _ test)
  rw [← aa.1,← bb.1,(g.fields test).2.2.2]

theorem Readback.line (g : Readback s d t u z a b R) (test : R U V') (lt : j < lo (triples a)) :
    symbolAt s.P s.B s.C s.E d u (lo (oldTriple a j)) = symbolAt s.P s.B s.C s.E t u (lo (oldTriple b j)) ∧
    lo (hi (oldTriple a j)) = lo (hi (oldTriple b j)) ∧
    render s d u z U (hi (hi (oldTriple a j))) = render s t u z V' (hi (hi (oldTriple b j))) := by
  have e := congrArg (fun p => look p j) (g.fields test).2.2.2
  rw [(visible_rows s g.adj.au g.left.1 g.left.2 (g.leftKeys _ _ test)).2 _ lt,
    (visible_rows s g.adj.au g.right.1 g.right.2 (g.rightKeys _ _ test)).2 _ (g.count ▸ lt)] at e
  exact ⟨places_inj s g.adj.au (g.rows.2.1 _ _ test) (g.leftKeys _ _ test _ lt) (pair_split e).1,
    pair_split (pair_split e).2⟩

theorem Readback.parent (g : Readback s d t u z a b R) : ParentDisplay s.P s.B s.C s.E d t a b := by
  obtain ⟨U,V',test⟩ := g.rows.1
  have e := (g.fields test).2.1
  unfold parentAt at e
  by_cases az : lo (parentPart a) = 0
  · rw [ite_eq_left az] at e
    by_cases bz : lo (parentPart b) = 0
    · refine ⟨?_,iff_of_true az bz,fun ne => (ne az).elim⟩
      rw [optionalParentLabel,optionalParentLabel,ite_eq_left az,ite_eq_left bz]
    rw [ite_eq_right bz] at e
    exact (nz (pair_split e).1.symm).elim
  rw [ite_eq_right az] at e
  have bz : lo (parentPart b) ≠ 0 := by
    intro bz
    rw [ite_eq_left bz] at e
    exact nz (pair_split e).1
  rw [ite_eq_right bz] at e
  have p : Cross s.P s.B s.C s.E d t z (liftedParent s.P a) (liftedParent s.P b) := by
    apply (render_iff g.adj g.rows).mp
    intro A B ok
    have f := (g.fields ok).2.1
    rw [parentAt,parentAt,ite_eq_right az,ite_eq_right bz] at f
    exact (pair_split (pair_split f).2).2
  refine ⟨?_,iff_of_false az bz,fun _ => g.left.2.symm ▸ p⟩
  have len := p.1
  rw [liftedParent,liftedParent,lo_tab,lo_tab] at len
  rw [optionalParentLabel,optionalParentLabel,ite_eq_right az,ite_eq_right bz,len,(pair_split (pair_split e).2).1]

end IU4101Chart
