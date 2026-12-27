import IU4101ChartScreen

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



variable {i v : M.obj} {U V' u : N M}

def SeenAll (s : Setting M) (d : M.obj) (u a U : N M) :=
  ∀ j : N M, j < lo (triples a) → Occurs s d u U (symbolAt s.P s.B s.C s.E d u (lo (oldTriple a j)))

theorem included (d : M.obj) (u a : N M) : SeenAll s d u a (keyRow a) := by
  intro j lt
  obtain ⟨m,ml,eq⟩ := key_row_hit a lt
  exact ⟨m,ml,by rw [eq]; rfl⟩

theorem occurs_left {p q : N M} (o : Occurs s d r p x) : Occurs s d r (append p q) x := by
  obtain ⟨j,hj,g⟩ := o
  obtain ⟨l,lh,e⟩ := (append_members p q _).mpr (.inl ⟨j,hj,rfl⟩)
  exact ⟨l,lh,by rw [e,g]⟩

theorem occurs_other {s : Setting M} (p : Cross s.P s.B s.C s.E d t u U V')
    (o : Occurs s d u U x) : Occurs s t u V' x := by
  obtain ⟨j,hj,eq⟩ := o
  exact ⟨j,p.1 ▸ hj,(p.2 j hj).symm.trans eq⟩

def Complete (s : Setting M) (d t i v : M.obj) (k l U V' : N M) :=
  Agreed s d t i v k l U V' ∧ SeenAll s d (rankIndex s.P i) (full s d v k) U ∧
    SeenAll s t (rankIndex s.P i) (full s t v l) V'

theorem covering (act : Actual s h D₀) (e : Earlier s h d t v) (pr : IU4102.succ i v)
    (ans : lookups s h d t i v k l) (a : N M) :
    ∃ U V', Complete s d t i v k l U V' ∧ Occurs s d (rankIndex s.P i) U
      (symbolAt s.P s.B s.C s.E d (rankIndex s.P i) a) := by
  let u := rankIndex s.P i
  let p := full s d v k
  let q := full s t v l
  obtain ⟨y,test⟩ := copied_free s (d:=t) (t:=d) (r:=u) (e.below i (IU4103.succMem pr)).symm (keyRow q)
  obtain ⟨A,B,ok,hits⟩ := rich s h act e pr ans (append (append (keyRow p) y) (single a))
  refine ⟨A,B,⟨ok,?_,?_⟩,hits _ (occurs_append s (occurs_single s a))⟩
  · intro j lt
    exact hits _ (occurs_left s (occurs_left s (included s d u p j lt)))
  intro j lt
  have oy := occurs_other (s:=s) test (included s t u q j lt)
  exact occurs_other (s:=s) ok.1 (hits _ (occurs_left s (occurs_append s oy)))

theorem complete_samples (act : Actual s h D₀) (e : Earlier s h d t v) (pr : IU4102.succ i v)
    (ans : lookups s h d t i v k l) :
    Samples s d t (rankIndex s.P i) (Complete s d t i v k l) := by
  have all := covering s h act e pr ans
  obtain ⟨A,B,ok,_⟩ := all 0
  refine ⟨⟨A,B,ok⟩,fun _ _ yes => yes.1.1,?_⟩
  intro x hx
  obtain ⟨a,rfl⟩ := (alphabet_members _ _ _ _ _ _ _).mp hx
  obtain ⟨U,V',p,j,hj,g⟩ := all a
  exact ⟨U,V',j,p,hj,g⟩

end IU4101Chart
