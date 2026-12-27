import IU4101ChartOldDisplay
open IU4101LimitMarkerDigits IU4101LimitActualDigits IU4101LimitAlphabet IU4101LimitFreeBranch
open IU4101LimitBranchInjective IU4101LimitMessages IU4101CanonicalPaths IU4101LimitActualPath
open IU4101ClosedPathFreeze IU4101AddressedPacket IU4101SubtreeWordSwap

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



variable {p q f g : N M}

def Page (s : Setting M) (d t : M.obj) (r a b : N M) :=
  lo a = lo b ∧ Cross s.P s.B s.C s.E d t r (hi a) (hi b)

abbrev face (s : Setting M) (d : M.obj) (r p m f : N M) :=
  IU4101CanonicalLimitPacket.view s.P s.L s.B s.C s.E d r p m f

theorem page_iff (hr : Lim s r) (e : Earlier s h d t (rank s.P.I r)) (p q m n f g : N M) :
    Page s d t r (face s d r p m f) (face s t r q n g) ↔
    limitLine s.P s.L s.W s.B s.C s.E d r p m f = limitLine s.P s.L s.W s.B s.C s.E t r q n g := by
  have hp : lo (before s d r p) = lo p := lo_tab _ _
  have hq : lo (before s t r q) = lo q := lo_tab _ _
  have a := (word_at_spec s.P s.B s.C s.E d r f).1
  have b := (word_at_spec s.P s.B s.C s.E t r g).1
  refine Iff.trans ?_ (tape_iff s hr e.left e.right (old:=historyOf s d r p) (alt:=historyOf s t r q)
    (k:=lo p) (l:=lo q) (m:=m) (p:=n) a b).symm
  change Page s d t r
    (cp (cp m (endpointLabelBody (before s d r p) f)) (endpointWord s.P s.L r (before s d r p) f))
    (cp (cp n (endpointLabelBody (before s t r q) g)) (endpointWord s.P s.L r (before s t r q) g)) ↔ _
  simp only [Page,lo_cp,hi_cp,endpointLabelBody,endpointWord]
  constructor
  · rintro ⟨eq,cross⟩
    obtain ⟨mm,lab⟩ := pair_split eq
    obtain ⟨free,num⟩ := pair_split lab
    obtain ⟨count,old⟩ := pair_split num
    have len := hp.symm.trans (count.trans hq)
    have sizes : lo (liftedPathWords s.P s.L r (before s d r p)) =
        lo (liftedPathWords s.P s.L r (before s t r q)) := by
      change lo (blocks s.P s.L r (before s d r p) (lo (before s d r p))) =
        lo (blocks s.P s.L r (before s t r q) (lo (before s t r q)))
      rw [← count]
      exact blocks_length s.P s.L r count old (.inl rfl)
    obtain ⟨prefixEq,word⟩ := split_join sizes free cross
    exact ⟨len,mm,free,(op_inj (entry_equal (s:=s) word)).2,
      (history_iff s h hr e len).mpr ⟨old,prefixEq⟩⟩
  rintro ⟨len,mm,free,word,past⟩
  obtain ⟨old,prefixEq⟩ := (history_iff s h hr e len).mp past
  have cross : Cross s.P s.B s.C s.E d t r f g := by
    apply cross_entry
    rw [IU4101OrdinalWords.entry,IU4101OrdinalWords.entry,free,word]
  exact ⟨by rw [hp,hq,len,mm,free,old],cross_append prefixEq cross⟩

theorem limit_agreement (act : Actual s h D₀) (hr : Lim s r)
    (e : Earlier s h d t (rank s.P.I r)) : agrees s h d t (rank s.P.I r) := by
  intro k l
  rw [limit_views s h act e hr,rungs_iff s h hr e]
  let a := field s d r k
  let b := field s t r l
  have goal := page_iff s h hr e (lo a) (lo b) (lo (hi a)) (lo (hi b)) (hi (hi a)) (hi (hi b))
  simp only [SameView,width,IU4101Fusion.letter,term,bookOf,IU4101CanonicalRawPoint.lowerView,
    ite_eq_right hr.2.1,ite_eq_left hr.2,rank_index_read hr.1]
  exact goal

theorem agreement (act : Actual s h D₀) : ¬ IU4101Lock.Disagreement s h := by
  intro bad
  obtain ⟨_,_,_,e,hr,fail⟩ := first_limit s h act bad
  exact fail (limit_agreement s h act hr e)

end IU4101Chart
