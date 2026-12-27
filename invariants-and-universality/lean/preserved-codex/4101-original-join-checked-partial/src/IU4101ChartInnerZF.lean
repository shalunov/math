import IU4101ChartMatrices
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



def copyFormula : IU4102.F → IU16410.Formula
  | .eq i j => .eq i j
  | .mem i j => .mem i j
  | .bot => .bot
  | .imp a b => .imp (copyFormula a) (copyFormula b)
  | .all a => .all (copyFormula a)

theorem holds_copy (φ : IU4102.F) (ρ : Nat → M.obj) :
    (copyFormula φ).holds M.mem ρ ↔ IU4102.sat φ ρ := by
  induction φ generalizing ρ with
  | eq => rfl
  | mem => rfl
  | bot => rfl
  | imp _ _ hp hq => exact imp_congr (hp ρ) (hq ρ)
  | all _ h => exact forall_congr' (fun x => h (IU4102.push x ρ))

theorem model_zf (K : Model.{u}) (hw : IU4102.omega K.omega) : IU4102.ZF K.obj := by
  refine ⟨K.ext,?_,⟨K.omega,hw.1⟩,fun x y => ⟨K.pair x y,K.pair_spec x y⟩,
    fun x => ⟨K.sUnion x,K.union_spec x⟩,fun x => ⟨K.power x,K.power_spec x⟩,?_,?_⟩
  · intro a pos
    exact K.foundation a (fun h => pos (h.symm ▸ K.empty_spec))
  · intro φ ρ a
    obtain ⟨b,hb⟩ := K.separation (copyFormula φ) ρ a
    exact ⟨b,fun x => (hb x).trans (and_congr_right fun _ => holds_copy φ _)⟩
  · intro φ ρ a one
    have unique (x : K.obj) (hx : K.mem x a) :
        ∃ y, (copyFormula φ).holds K.mem (IU16410.push y (IU16410.push x ρ)) ∧
          ∀ z, (copyFormula φ).holds K.mem (IU16410.push z (IU16410.push x ρ)) → z = y := by
      obtain ⟨y,hy⟩ := one x hx
      exact ⟨y,(holds_copy φ _).mpr ((hy y).mpr rfl),
        fun z hz => (hy z).mp ((holds_copy φ _).mp hz)⟩
    obtain ⟨b,hb⟩ := K.replacement (copyFormula φ) ρ a unique
    exact ⟨b,fun y => (hb y).trans (exists_congr fun x =>
      and_congr_right fun _ => holds_copy φ _)⟩

theorem inner_zf (p : Real M) : IU4102.ZF (inner p).obj :=
  model_zf _ (innerOmega p)

end IU4101Chart
