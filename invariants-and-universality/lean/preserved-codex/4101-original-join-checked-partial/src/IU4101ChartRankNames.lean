import IU4101ChartRankImage
open IU4101Dictionary IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative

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



def Names (E G x : M.obj) (i : N M) :=
  (i = 0 ∨ M.atPair E (0 : N M).v i.v) ∧ M.atPair G i.v x

theorem names_d (E G : M.obj) {x : Γ → M.obj} {n : Γ → N M}
    (dx : V A x) (dn : Num A n) : D A (fun t => Names E G (x t) (n t)) :=
  ((dn.eq (Num.const _)).or (((V.const _).ord dn.v).mem (V.const E))).and
    ((dn.v.ord dx).mem (V.const G))

variable (p : Real M)
def NamesExact (E G : (inner p).obj) :=
  ∀ (y : (inner p).obj) (j : N (inner p)), Names E G y j ↔
    RankKey s ((inclusion p).i y) ((inclusion p).number j)

theorem rank_names {E : (inner p).obj} (code : OrderedImage s p E) :
    ∃ α G : (inner p).obj, (inclusion p).i α = s.P.a ∧ NamesExact s p E G := by
  let J := inclusion p
  obtain ⟨G,cl,tot,un⟩ := Brief824.Rank.ranks_exist (parameter p).1.1 (order_wf s p code)
  have top : RankKey s s.P.a (J.number 0) := .inl ⟨rfl,J.number_zero⟩
  obtain ⟨α,_,ea⟩ := J.initial.value (x := (0 : N (inner p)).v)
    (rank_image s p code cl tot un top)
  refine ⟨α,G,ea,?_⟩
  intro y j
  constructor
  · rintro ⟨active,h⟩
    have ex : ∃ x, RankKey s x (J.number j) := by
      rcases active with e|e
      · exact ⟨s.P.a,e.symm ▸ top⟩
      obtain ⟨_,x,_,hx,_⟩ := (code _ _).mp e
      exact ⟨x,hx⟩
    obtain ⟨x,key⟩ := ex
    obtain ⟨z,v,eq⟩ := J.initial.value (x := j.v) (rank_image s p code cl tot un key)
    have yz := un _ _ _ h ((val_iff _ _ _).mp v)
    exact (show J.i y = x from (congrArg J.i yz).trans eq).symm ▸ key
  · intro key
    refine ⟨?_,(val_iff _ _ _).mp ((J.initial.valAbs G j.v y).mp
      (rank_image s p code cl tot un key))⟩
    rcases key_le s key with lt|eq
    · exact .inr ((code _ _).mpr ⟨_,_,top,key,lt⟩)
    · exact .inl (J.number_inj (key_num s key (eq.symm ▸ top)))

theorem old_count {α E G : (inner p).obj} (eq : (inclusion p).i α = s.P.a)
    (correct : NamesExact s p E G) :
    IU4102.emb (IU4102.el α) (IU4102.el (inner p).omega) := by
  let I := inner p
  let J := inclusion p
  let P (y n : I.obj) := ∃ i : N I, i.v = n ∧ Names E G y i
  let f (y : I.obj) := pick I.empty (P y)
  have df : V (base I) f := by
    apply (V.const I.empty).pick (r := P)
    apply D.exN
    let i := Num.norm (V.last (base I).up)
    exact (i.v.eq (V.last (base I)).up).and (names_d E G (V.root I).up.up i)
  have real (y : I.obj) (hy : I.mem y α) : P y (f y) := by
    obtain ⟨n,k⟩ := key_at s (x := J.i y) (.inl (eq ▸ (J.initial.mem _ _).mpr hy))
    obtain ⟨i,rfl⟩ := J.number_surj n
    have hi : P y i.v := ⟨i,rfl,(correct y i).mpr k⟩
    have un (z : I.obj) (h : P y z) : z = i.v := by
      obtain ⟨j,rfl,hj⟩ := h
      exact congrArg N.v (J.number_inj (key_num s ((correct _ _).mp hj) k))
    exact (show f y = i.v from pick_spec hi un).symm ▸ hi
  obtain ⟨gr,g⟩ := built_graph α df (P:=IU4102.el I.omega) (by
    intro y hy
    obtain ⟨i,e,_⟩ := real _ hy
    exact e ▸ i.ok)
  refine ⟨_,gr,?_⟩
  intro x y n h k
  obtain ⟨hx,ex⟩ := (g _ _).mp h
  obtain ⟨hy,ey⟩ := (g _ _).mp k
  obtain ⟨i,ei,xi⟩ := real _ hx
  obtain ⟨j,ej,yj⟩ := real _ hy
  have ij : i = j := N.ext (ei.trans (ex.symm.trans (ey.trans ej.symm)))
  subst j
  exact J.initial.one _ _ (key_obj s ((correct _ _).mp xi) ((correct _ _).mp yj))

end IU4101Chart
