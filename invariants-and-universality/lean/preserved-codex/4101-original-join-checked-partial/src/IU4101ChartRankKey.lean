import IU4101ChartInnerChoice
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



def RankKey (x : M.obj) (n : N M) :=
  (x = s.P.a ∧ n = 0) ∨ (M.mem x s.P.a ∧ n = S (asN M (IU823FO.read M s.P.I x)))

theorem rank_num {x : Γ → M.obj} {i : Γ → N M} (u : V A x) (v : Num A i) :
    D A (fun t => RankKey s (x t) (i t)) :=
  ((u.eq (V.const _)).and (v.eq (Num.const _))).or
    ((u.mem (V.const _)).and (v.eq (Num.norm ((V.const s.P.I).rd u)).s))

theorem key_le (e : RankKey s x k) : IU4102.le x s.P.a :=
  e.elim (fun h => .inr h.1) (fun h => .inl h.1)

theorem key_at (e : IU4102.le x s.P.a) : ∃ k, RankKey s x k := by
  rcases e with h|rfl
  · exact ⟨_,.inr ⟨h,rfl⟩⟩
  · exact ⟨0,.inl ⟨rfl,rfl⟩⟩

theorem key_num (e : RankKey s x k) (f : RankKey s x l) : k = l := by
  rcases e with ⟨rfl,rfl⟩|⟨hx,rfl⟩ <;> rcases f with ⟨h,rfl⟩|⟨h,rfl⟩
  · rfl
  · exact (IU4103.irr s.P.H _ h).elim
  · exact (IU4103.irr s.P.H _ (h ▸ hx : M.mem s.P.a s.P.a)).elim
  · rfl

theorem key_obj (e : RankKey s x k) (f : RankKey s y k) : x = y := by
  rcases e with ⟨rfl,rfl⟩|⟨hx,rfl⟩ <;> rcases f with ⟨h,g⟩|⟨h,g⟩
  · exact h.symm
  · exact (sn _ g.symm).elim
  · exact (sn _ g).elim
  · have xx := legal_read_old s.P.index hx
    have yy := legal_read_old s.P.index h
    have ex := (IU4103.typed s.P.index xx).2
    have ey := (IU4103.typed s.P.index yy).2
    have he := injS g
    have ux := asN_v (⟨_,ex⟩ : N M)
    have uy := asN_v (⟨_,ey⟩ : N M)
    have xy : IU823FO.read M s.P.I x = IU823FO.read M s.P.I y :=
      congrArg N.v (ux.symm.trans (he.trans uy))
    exact s.P.one _ _ _ xx (xy.symm ▸ yy)

def Jump (i j : N M) :=
  ∃ x y : M.obj, RankKey s x i ∧ RankKey s y j ∧ M.mem y x

theorem d_jump {i j : Γ → N M} (u : Num A i) (v : Num A j) :
    D A (fun t => Jump s (i t) (j t)) := by
  apply D.ex
  apply D.ex
  let x := (V.last A).up
  let y := V.last A.up
  exact (rank_num s x u.up.up).and ((rank_num s y v.up.up).and (y.mem x))

end IU4101Chart
