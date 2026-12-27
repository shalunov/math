import IU4101ChartRelativeReduction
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



variable {p : Real M} {b c T A₀ L O g : M.obj}
variable (P : PresentationIn s p b c T A₀ L O)

theorem quotient_of_borel (ad : IU4102.AD M.omega)
    (ba : IU4102.le b s.P.a) (ca : IU4102.le c s.P.a) (pc : ¬ IU4102.void c)
    (red : IU4101.Reduction M.omega s.P.X s.R s.J b s.C s.E c T g) :
    IU4102.emb (IU4102.row s.Q b) (IU4102.row s.Q c) := by
  obtain ⟨p,S,rep,geom,att⟩ := geometry s ad
  have dom := IU4101.rowSet s.tower.2.2.1 (.inr (Eq.refl s.P.a))
  have internal := IU4101.cutInternal s.P.H geom s.trees.height ba dom
  obtain ⟨k,gk,ok,ek⟩ := IU4101.cutGraph s.P.H geom s.trees.height ba dom
  obtain ⟨h,gh,eh⟩ := IU4101.chain s.P.H rep.quotient gk
  have onto : IU4101.onto h (IU4101.AtCut s.Q S s.P.a b) := by
    intro z hz
    obtain ⟨r,rz⟩ := ok _ hz
    obtain ⟨x,xr⟩ := rep.surj _ (IU4103.typed gk rz).1
    exact ⟨_,(eh x z).mpr ⟨_,xr,rz⟩⟩
  obtain ⟨q,gq,_,eq,_⟩ := IU4101.quotientMap s.P.H s.tower s.trees.ladders s.trees.height ca pc
  obtain ⟨f,gf,inj,_⟩ := descendExact s.P.H internal gh onto gq red.1 (by
    intro x y u v xu yv
    obtain ⟨r,xr⟩ := IU4103.total rep.quotient (IU4103.typed red.1 xu).1
    obtain ⟨t,yt⟩ := IU4103.total rep.quotient (IU4103.typed red.1 yv).1
    have hr := (IU4103.typed rep.quotient xr).2
    have ht := (IU4103.typed rep.quotient yt).2
    obtain ⟨i,ri⟩ := IU4103.total gk hr
    obtain ⟨j,tj⟩ := IU4103.total gk ht
    have xi := (eh x i).mpr ⟨_,xr,ri⟩
    have yj := (eh y j).mpr ⟨_,yt,tj⟩
    exact (IU4101.kerEq gh xi yj).trans ((IU4101.kerEq gk ri tj).symm.trans
      ((ek r t hr ht).trans ((rep.agree _ ba _ _ _ _ xr yt).symm.trans
        ((red.2.2 _ _ _ _ xu yv).trans ((eq u v (IU4103.typed red.1 xu).2
          (IU4103.typed red.1 yv).2).symm))))))
  exact IU4103.compose s.P.H (IU4101.lowerCut s.P.H s.P.hw s.trees.height ba att) ⟨f,gf,inj⟩

theorem injection_iff (ad : IU4102.AD M.omega) {C E Q : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q)
    (ba : IU4102.le b s.P.a) (cb : M.mem c b) :
    IU4102.emb (IU4102.row Q b) (IU4102.row Q c) ↔ Descent s b c := by
  refine ⟨fun rev => (injection_descent s ad lad tw ba cb rev).2,?_⟩
  rintro ⟨T,g,A₀,L₀,O,p,P,W,R,d,_,red,_⟩
  have pc : ¬ IU4102.void c := fun z => P.positive
    (((inclusion p).initial.voidAbs _).mp (P.target.symm ▸ z))
  have ca : IU4102.le c s.P.a := .inl (IU4103.subOfLe s.trees.height ba _ cb)
  have rev := quotient_of_borel s ad ba ca pc red
  have cross := actualCrossLadderRows s.P.H s.P.hw s.trees.height s.trees.ladders lad
    s.tower tw ⟨s.P.I,s.P.index,s.P.one⟩
  exact IU4103.compose s.P.H (cross _ ba).2 (IU4103.compose s.P.H rev (cross _ ca).1)

end IU4101Chart
