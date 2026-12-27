import IU4101ChartLadderDown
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



theorem order_code (p : Real M) {q : Real M} {r : Real (inner p)}
    (tracks : Tracks s q) (image : (inclusion p).real r = q) : ∃ E, OrderedImage s p E := by
  let J := inclusion p
  obtain ⟨E,_,rd⟩ := actual_matrix (M:=inner p)
    (fun i j => (inner p).mem (cp 0 (cp i j)).v r.v)
    (fun a b => ((Num.const _).cp (a.cp b)).v.mem (V.const r.v))
  refine ⟨E,?_⟩
  intro i j
  have eq : J.i r.v = q.v := congrArg Real.v image
  have key : J.number (cp 0 (cp i j)) = cp 0 (cp (J.number i) (J.number j)) := by
    rw [J.cp_abs,J.number_zero,J.cp_abs]
  refine (val_iff E _ _).symm.trans ((rd i j).trans ((J.initial.mem _ _).symm.trans ?_))
  rw [eq,← show (J.number (cp 0 (cp i j))).v = J.i (cp 0 (cp i j)).v from rfl,key]
  exact tracks.1 _ _

structure RelativeTower (p : Real M) where
  a : (inner p).obj
  L : (inner p).obj
  C : (inner p).obj
  E : (inner p).obj
  Q : (inner p).obj
  height : (inclusion p).i a = s.P.a
  steps : (inclusion p).i L = s.L
  count : IU4102.emb (IU4102.el a) (IU4102.el (inner p).omega)
  ord : IU4102.ord a
  ladder : IU4102.ladder (inner p).omega a L
  tower : IU4102.tower (inner p).omega a L C E Q

theorem relative_tower (p : Real M) {q : Real M} {r : Real (inner p)}
    (tracks : Tracks s q) (image : (inclusion p).real r = q) :
    Nonempty (RelativeTower s p) := by
  let J := inclusion p
  obtain ⟨E,edge⟩ := order_code s p tracks image
  obtain ⟨a,G,ea,correct⟩ := rank_names s p edge
  obtain ⟨L,el⟩ := old_ladder s p tracks image ea correct
  have count := old_count s p ea correct
  have oa := ord_down J (α := a) (by rw [ea];exact s.trees.height)
  have lad := ladder_down J (α := a) (L := L) (by rw [ea,el];exact s.trees.ladders)
  obtain ⟨C,F,Q,tw⟩ := towerExists (inner_zf p) (innerOmega p) oa lad
  exact ⟨a,L,C,F,Q,ea,el,count,oa,lad,tw⟩

variable {p : Real M} (T : RelativeTower s p)

theorem inner_slots :
    ∀ i, (inner p).mem i T.a → IU4102.lim i → ∀ k, LadderDomain T.L i k ↔
      (inner p).mem k (inner p).omega := by
  let J := inclusion p
  intro i hi li k
  have ia : M.mem (J.i i) s.P.a := T.height ▸ (J.initial.mem _ _).mpr hi
  have ls := s.trees.spaced.omegaSlots _ ia ((J.initial.limAbs i).mpr li) (J.i k)
  rw [← T.steps] at ls
  change LadderDomain (J.i T.L) (J.i i) (J.i k) ↔ M.mem (J.i k) M.omega at ls
  rw [J.ladder_domain_abs] at ls
  refine Iff.trans ?_ (ls.trans ?_)
  · exact ⟨fun a => ⟨k,a,rfl⟩,fun ⟨z,h,e⟩ => J.initial.one _ _ e ▸ h⟩
  · rw [← J.omega]
    exact J.initial.mem _ _

theorem pull_levels {b c : M.obj} (ba : IU4102.le b s.P.a)
    (cb : M.mem c b) (pc : ¬ IU4102.void c) :
    ∃ u v, IU4102.le u T.a ∧ (inner p).mem v u ∧ ¬ IU4102.void v ∧
      (inclusion p).i u = b ∧ (inclusion p).i v = c := by
  let J := inclusion p
  have upper : ∃ u, IU4102.le u T.a ∧ J.i u = b := by
    rcases ba with lt|rfl
    · obtain ⟨u,hu,e⟩ := (J.initial.down T.a b).mp (T.height.symm ▸ lt)
      exact ⟨u,.inl hu,e⟩
    exact ⟨_,.inr rfl,T.height⟩
  obtain ⟨u,hu,rfl⟩ := upper
  obtain ⟨v,hv,rfl⟩ := (J.initial.down _ _).mp cb
  exact ⟨u,v,hu,hv,fun h => pc ((J.initial.voidAbs _).mpr h),rfl,rfl⟩

end IU4101Chart
