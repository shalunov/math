import IU4101ChartReadback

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



variable {u z : N M} {R : N M → N M → Prop}
variable {s : Setting M}

theorem entry_equal (h : Cross s.P s.B s.C s.E d t r a b) :
    IU4101OrdinalWords.entry s.P s.B s.C s.E d r a =
    IU4101OrdinalWords.entry s.P s.B s.C s.E t r b := by
  rw [IU4101OrdinalWords.entry,IU4101OrdinalWords.entry,h.1]
  congr 1
  have spec := word_at_spec s.P s.B s.C s.E
  apply IU311Internal.On.ext (h.1 ▸ (spec d r a).1.1) (spec t r b).1.1
  intro v hv
  let k := (⟨v,IU311Internal.bounded_nat (lo b) v hv⟩ : N M)
  have ka : k < lo a := h.1.symm ▸ (show k < lo b from hv)
  rw [(spec d r a).2 _ ka,(spec t r b).2 _ hv,show asN M v = k from asN_v k]
  exact h.2 _ ka

theorem realize_equal (left : sRank a = u ∧ rRank a = z) (right : sRank b = u ∧ rRank b = z)
    (scalar : integer a = integer b)
    (middle : Cross s.P s.B s.C s.E d t z (main a) (main b))
    (count : lo (triples a) = lo (triples b))
    (fields : ∀ j, j < lo (triples a) →
      symbolAt s.P s.B s.C s.E d u (lo (oldTriple a j)) = symbolAt s.P s.B s.C s.E t u (lo (oldTriple b j)) ∧
      lo (hi (oldTriple a j)) = lo (hi (oldTriple b j)) ∧
      Cross s.P s.B s.C s.E d t z (hi (hi (oldTriple a j))) (hi (hi (oldTriple b j)))) :
    realize s.P s.B s.C s.E d a = realize s.P s.B s.C s.E t b := by
  have eq : triplesAt s.P s.B s.C s.E d u z (triples a) = triplesAt s.P s.B s.C s.E t u z (triples b) := by
    have spec := triples_read s.P s.B s.C s.E
    apply IU311Internal.On.ext (count ▸ (spec d u z (triples a)).1) (spec t u z (triples b)).1
    intro v hv
    let k := (⟨v,IU311Internal.bounded_nat (lo (triples b)) v hv⟩ : N M)
    have ka : k < lo (triples a) := count.symm ▸ (show k < lo (triples b) from hv)
    obtain ⟨key,num,word⟩ := fields k ka
    unfold oldTriple at key num word
    rw [(spec d _ _ _).2 _ ka,(spec t _ _ _).2 _ hv,show asN M v = k from asN_v k,
      tripleAt,tripleAt,keyAt,keyAt,key,num,entry_equal (s:=s) word]
  unfold IU4101PhysicalCandidate.realize
  rw [left.1,left.2,right.1,right.2]
  change M.ordered (integer a).v (M.ordered (IU4101OrdinalWords.entry s.P s.B s.C s.E d z (main a))
    (M.ordered (lo (triples a)).v (triplesAt s.P s.B s.C s.E d u z (triples a)))) =
    M.ordered (integer b).v (M.ordered (IU4101OrdinalWords.entry s.P s.B s.C s.E t z (main b))
    (M.ordered (lo (triples b)).v (triplesAt s.P s.B s.C s.E t u z (triples b))))
  rw [scalar,entry_equal (s:=s) middle,count,eq]

theorem Related.realized (g : Related s d t a b) :
    realize s.P s.B s.C s.E d a = realize s.P s.B s.C s.E t b :=
  realize_equal (s:=s) ⟨rfl,rfl⟩ ⟨g.sr.symm,g.rr.symm⟩ g.shape.scalar g.mainEq g.shape.count
    (fun j lt => ⟨(g.fields _ lt).1,(g.shape.lengths j lt).1,(g.fields _ lt).2⟩)

theorem Readback.realized (g : Readback s d t u z a b R) :
    realize s.P s.B s.C s.E d a = realize s.P s.B s.C s.E t b := by
  obtain ⟨_,_,p⟩ := g.rows.1
  refine realize_equal (s:=s) g.left g.right (g.fields p).1
    ((render_iff g.adj g.rows).mp (fun _ _ w => (g.fields w).2.2.1)) g.count ?_
  intro j lt
  exact ⟨(g.line p lt).1,(g.line p lt).2.1,
    (render_iff g.adj g.rows).mp (fun _ _ w => (g.line w lt).2.2)⟩

end IU4101Chart
