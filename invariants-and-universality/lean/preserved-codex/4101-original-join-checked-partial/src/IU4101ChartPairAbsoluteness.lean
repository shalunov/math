import IU4101ChartPairLimit
open IU4101Dictionary IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative
open InvariantsUniversality.Chapter6.InternalJ IU4101ProductRows IU4101Cantor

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



theorem link_abs {p : Real M} (R a : (inner p).obj) (k l : N (inner p)) :
    Link R a k l ↔ Link ((inclusion p).i R) ((inclusion p).i a)
      ((inclusion p).number k) ((inclusion p).number l) := by
  let J := inclusion p
  unfold Link
  rw [← J.cp_abs,← J.object_read]
  exact (J.initial.mem _ _).symm

theorem link_past {R F a b : M.obj} (past : IU4103.past F a R)
    (lt : M.mem b a) (k l : N M) : Link R b k l ↔ Link F b k l := by
  have e : M.atPair R b = M.atPair F b := funext fun z =>
    propext ((val_iff _ _ _).symm.trans ((IU4103.valPast past).trans
      ((and_iff_right lt).trans (val_iff _ _ _))))
  unfold Link IU823FO.read
  rw [e]

def PairCorrect (F d t a : M.obj) :=
  ∀ k l, Link F a k l ↔ valueClass s.B s.C s.E d a k = valueClass s.B s.C s.E t a l

theorem correct_d (F d t : M.obj) : D (base M) (PairCorrect s F d t) := by
  apply D.allN
  apply D.allN
  let k := Num.norm (V.last (base M)).up
  let l := Num.norm (V.last (base M).up)
  let a := (V.root M).up.up
  exact ((k.cp l).v.mem ((V.const F).rd a)).iff
    ((class_at_code s.C s.E a (evaluated_code s.B a (V.const d) k)).eq
      (class_at_code s.C s.E a (evaluated_code s.B a (V.const t) l)))

theorem exact_transfer {p : Real M} (F x y a : (inner p).obj) :
    PairCorrect s ((inclusion p).i F) ((inclusion p).i x) ((inclusion p).i y) ((inclusion p).i a)
      ↔ SlotExact s p F x y a := by
  let J := inclusion p
  constructor
  · exact fun h k l => (link_abs F a k l).trans (h _ _)
  · intro h k l
    obtain ⟨i,rfl⟩ := J.number_surj k
    obtain ⟨j,rfl⟩ := J.number_surj l
    exact (link_abs F a i j).symm.trans (h i j)

theorem all_pairs {p : Real M} {W : WiringData (inner p)} (w : Wired s p W)
    {α F x y : (inner p).obj} (height : (inclusion p).i α = s.P.a)
    (hx : M.mem ((inclusion p).i x) s.P.X) (hy : M.mem ((inclusion p).i y) s.P.X)
    (trace : TracePair W α x y F) (a : (inner p).obj) (ha : (inner p).mem a α) :
    SlotExact s p F x y a := by
  let J := inclusion p
  let Bad (u : M.obj) := M.mem u s.P.a ∧ ¬ PairCorrect s (J.i F) (J.i x) (J.i y) u
  have defn : D (base M) Bad :=
    ((V.root M).mem (V.const s.P.a)).and (correct_d s (J.i F) (J.i x) (J.i y)).neg
  apply Classical.byContradiction
  intro bad
  have ax : M.mem (J.i a) s.P.a := height ▸ (J.initial.mem _ _).mpr ha
  obtain ⟨u,_,⟨ua,wrong⟩,mn⟩ := minimal_rank s defn
    ⟨J.i a,.inl ax,ax,fun h => bad ((exact_transfer s F x y a).mp h)⟩
  obtain ⟨v,va,rfl⟩ := (J.initial.down α u).mp (height.symm ▸ ua)
  obtain ⟨R,past,eq⟩ := trace v va
  have earlier (i : (inner p).obj) (iv : (inner p).mem i v) : SlotExact s p R x y i := by
    have lt := (J.initial.mem _ _).mpr iv
    have e : PairCorrect s (J.i F) (J.i x) (J.i y) (J.i i) := Classical.byContradiction
      (fun h => mn _ lt ⟨s.trees.height.1 _ ua _ lt,h⟩)
    exact fun k l => (link_past past iv k l).trans ((exact_transfer s _ _ _ _).mp e k l)
  apply wrong
  apply (exact_transfer s _ _ _ _).mpr
  intro k l
  unfold Link
  rw [eq,pair_step_read]
  exact rule_exact s w ua hx hy earlier k l

end IU4101Chart
