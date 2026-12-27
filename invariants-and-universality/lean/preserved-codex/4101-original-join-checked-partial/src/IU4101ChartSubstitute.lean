import IU4101ChartBasisSource
open IU4101Dictionary IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative
open InvariantsUniversality.Chapter6.InternalJ IU4101ProductRows IU4101Cantor

open IU4101RawNameCircuit IU4101CircuitUnion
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



def viaGate (L : M.obj) (p : N M → N M) (g d : N M) :=
  lo g = 1 ∧ ∃ j : N M, IU4102.val L (hi g).v j.v ∧ d = gate 0 (p j)

theorem value_formula (E : M.obj) {a b : Γ → N M} (da : Num A a) (db : Num A b) :
    D A (fun t => IU4102.val E (a t).v (b t).v) :=
  ((da.v.ord db.v).mem (V.const E)).congr (fun _ => (val_iff _ _ _).symm)

theorem via_gate_code (L : M.obj) {p : N M → N M} (dp : MapCode p) : NumRel (viaGate L p) := by
  intro Γ A g d dg dd
  refine (dg.lo.eq (Num.const 1)).and ?_
  apply D.exN
  let j := Num.norm (V.last A)
  exact (value_formula L dg.hi.up j).and (dd.up.eq ((Num.const 0).cp (dp j)))

def Relays (E F L : M.obj) (p : N M → N M) (g d : N M) :=
  IU4101CircuitUnion.Edges E F g d ∨ viaGate L p g d

theorem minimal_gate {E U : M.obj} (wf : IU4101.Founded M.omega E)
    (a : N M) (mem : ∃ i : N M, M.mem (gate a i).v U) :
    ∃ i : N M, M.mem (gate a i).v U ∧
      ∀ j : N M, IU4102.val E i.v j.v → ¬ M.mem (gate a j).v U := by
  obtain ⟨i,h⟩ := mem
  obtain ⟨V',hv⟩ := sep M.omega (((Num.const a).cp (Num.norm (V.root M))).v.mem (V.const U))
  have read (k : N M) : M.mem k.v V' ↔ M.mem (gate a k).v U := by
    rw [hv,asN_v,and_iff_right k.ok]; rfl
  obtain ⟨v,u,f⟩ := wf V' (fun _ t => ((hv _).mp t).1) (fun neg => neg _ ((read _).mpr h))
  let n : N M := ⟨v,((hv _).mp u).1⟩
  exact ⟨n,(read n).mp u,fun j e v => f _ e ((read j).mpr v)⟩

theorem relays_well {E F L G : M.obj} {p : N M → N M}
    (fe : IU4101.Founded M.omega E) (ff : IU4101.Founded M.omega F)
    (mg : IU4101.Matrix M.omega G)
    (ed : ∀ i j : N M, IU4102.val G i.v j.v ↔ Relays E F L p i j) :
    IU4101.Founded M.omega G := by
  intro U us ne
  by_cases z : ∃ i : N M, M.mem (gate 0 i).v U
  · obtain ⟨i,t,ok⟩ := minimal_gate fe _ z
    refine ⟨_,t,fun j h v => ?_⟩
    let k : N M := ⟨j,(IU4101.matrixType mg h).2⟩
    have e := (ed _ k).mp h
    simp only [Relays,IU4101CircuitUnion.Edges,viaGate,gate,lo_cp,hi_cp,nz.symm,
      true_and,false_and,or_false] at e
    have en : gate 0 (hi k) = k := by unfold gate; rw [←e.1,IU4101DenseMixed.pair_split]
    exact ok (hi k) e.2 (en.symm ▸ v)
  by_cases o : ∃ i : N M, M.mem (gate 1 i).v U
  · obtain ⟨i,t,ok⟩ := minimal_gate ff _ o
    refine ⟨_,t,fun j h v => ?_⟩
    let k : N M := ⟨j,(IU4101.matrixType mg h).2⟩
    have e := (ed _ k).mp h
    simp only [Relays,IU4101CircuitUnion.Edges,viaGate,gate,lo_cp,hi_cp,nz,
      true_and,false_and,false_or] at e
    rcases e with r|⟨_,_,r⟩
    · have en : gate 1 (hi k) = k := by unfold gate; rw [←r.1,IU4101DenseMixed.pair_split]
      exact ok _ r.2 (en.symm ▸ v)
    · exact z ⟨_,r ▸ (show M.mem k.v U from v)⟩
  obtain ⟨u,f⟩ := Classical.not_forall.mp ne
  have t : M.mem u U := Classical.byContradiction f
  let i : N M := ⟨u,us _ t⟩
  have bad (a : N M) (e : lo i = a) : ∃ j : N M, M.mem (gate a j).v U := by
    refine ⟨hi i,?_⟩
    unfold gate
    rw [←e,IU4101DenseMixed.pair_split]
    exact t
  refine ⟨_,t,fun j h _ => ?_⟩
  rcases (ed i ⟨j,(IU4101.matrixType mg h).2⟩).mp h with (q|q)|q
  · exact z (bad _ q.1)
  · exact o (bad _ q.1)
  · exact o (bad _ q.1)

end IU4101Chart
