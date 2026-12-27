import IU4101ChartAdjacent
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



def Fragmented (F : M.obj) :=
  ∀ r t, RecodedClasses M.omega s.P.a s.P.X s.P.O s.J r t →
    ∃ i f k x y z u, IU4102.val F i f ∧ M.mem k s.P.a ∧
      ((ForkAt s.P.X s.J s.B s.E k x y ∧ ForkAt s.P.X s.J s.B s.E k z u) ∨
       (StrictAt s.P.X s.J s.B s.E k x y ∧ StrictAt s.P.X s.J s.B s.E k z u)) ∧
      ¬ (Observed t f x y ↔ Observed t f z u)

def MissedFamily :=
  ∃ θ F t, IU4102.ord θ ∧ IU4101.MapList s.P.X s.J s.P.a θ F ∧
    IU4102.graph t (IU4102.el s.P.X) (IU4102.cls (IU4102.el s.P.X) (IU4102.meet s.J s.P.a)) ∧
    (∀ x D, IU4102.val t x D → IU4101.rawClass s.P.X s.J s.P.a x D) ∧
    (∀ l r, RawChart M.omega s.P.X l r → JointReindexing M.omega s.J s.P.a l r →
      ConstantWindow M.omega s.P.X F t l r) ∧ Fragmented s F

theorem family_exact (ad : IU4102.AD M.omega) :
    IU4101.Simultaneous M.omega s.P.X s.P.O s.J s.P.a ↔ ¬ MissedFamily s := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have criterion := diag.pairCriterion s.P.H s.P.hw s.trees.height s.trees.ladders s.tower
  rw [← criterion]
  constructor
  · rintro recode ⟨θ,F,t,hθ,ls,_,_,_,bad⟩
    obtain ⟨r,u,h,all⟩ := recode θ F hθ ls
    obtain ⟨i,f,k,x,y,z,v,fi,ka,types,ne⟩ := bad r u h
    have one := all i f fi k ka
    exact ne (types.elim (fun m => one.1 x y z v m.1 m.2)
      (fun m => one.2 x y z v m.1 m.2))
  · intro good θ F hθ ls
    obtain ⟨t,g,read,windows⟩ := diag.observerWindows s.P.H s.P.hw ad
    apply Classical.byContradiction
    intro none
    apply good
    refine ⟨θ,F,t,hθ,ls,g,read,windows θ F hθ ls,?_⟩
    intro r u h
    apply Classical.byContradiction
    intro no
    apply none
    refine ⟨r,u,h,?_⟩
    intro i f fi k ka
    exact ⟨fun x y z v m n => Classical.byContradiction
      (fun e => no ⟨i,f,k,x,y,z,v,fi,ka,.inl ⟨m,n⟩,e⟩),
      fun x y z v m n => Classical.byContradiction
      (fun e => no ⟨i,f,k,x,y,z,v,fi,ka,.inr ⟨m,n⟩,e⟩)⟩

theorem refine_family (sim : IU4101.Simultaneous M.omega s.P.X s.P.O s.J s.P.a) :
    IU4101.Simultaneous M.omega s.P.X s.R s.J s.P.a := by
  intro θ F hθ list
  obtain ⟨r,j,g,bo,cuts,red,eq⟩ := sim θ F hθ list
  have ret (i : N M) (x : M.obj) :
      IU4102.row s.R (IU4101BasisTransport.retained i).v x ↔ IU4102.row s.P.O i.v x :=
    (s.basis.single i x).1
  have borel := IU4101BasisTransport.borel_target_signed
    (fun _ _ h => (IU4103.typed g h).2) s.basis.signed_rows s.basis.rows
    (IU4101BasisTransport.borel_source_retained ret bo)
  exact ⟨r,j,g,borel,cuts,red,eq⟩

theorem exact_boundary (ad : IU4102.AD M.omega) {L C E Q : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q) :
    IU4101.Both M.omega s.P.X s.P.O s.J s.P.a Q ↔
      ¬ MissedFamily s ∧ ¬ DirectFailure s Q := by
  rw [← family_exact s ad,← threshold_failure s ad lad tw]
  have h := threshold_boundary s ad lad tw
  rw [pair_criterion] at h
  exact ⟨fun ⟨tests,sim⟩ => ⟨sim,(h.mp ⟨tests,refine_family s sim⟩).2⟩,
    fun ⟨sim,good⟩ => ⟨(h.mpr ⟨refine_family s sim,good⟩).1,sim⟩⟩

end IU4101Chart
