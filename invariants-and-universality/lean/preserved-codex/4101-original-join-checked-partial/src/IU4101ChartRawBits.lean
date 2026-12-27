import IU4101ChartRawRows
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



def SourceBits (q : Real M) :=
  (∀ j : N M, M.mem (cp 0 j).v q.v ↔ Wide s j) ∧
  (∀ j i k n m : N M, M.mem (cp (S 0) (cp j (cp i (cp k (cp n m))))).v q.v ↔ Probe s j i k n m)

theorem make_real (P : N M → Prop) (d : D (base M) (fun x => P (asN M x))) :
    ∃ r : Real M, ∀ i : N M, M.mem i.v r.v ↔ P i := by
  obtain ⟨U,hU⟩ := sep M.omega d
  exact ⟨⟨U,fun x hx => ((hU x).mp hx).1⟩,fun i =>
    (hU i.v).trans (by rw [asN_v];exact and_iff_right i.ok)⟩

theorem write_source : ∃ r, SourceBits s r := by
  let R (v : N M) :=
    (lo v = 0 ∧ Wide s (hi v)) ∨
    (lo v = S 0 ∧ Probe s (lo (hi v)) (lo (hi (hi v))) (lo (hi (hi (hi v))))
      (lo (hi (hi (hi (hi v))))) (hi (hi (hi (hi (hi v))))))
  have d : D (base M) (fun x => R (asN M x)) := by
    let v := Num.norm (V.root M)
    exact ((v.lo.eq (Num.const _)).and (wide_d s v.hi)).or
      ((v.lo.eq (Num.const _)).and (probe_d s v.hi.lo v.hi.hi.lo v.hi.hi.hi.lo
        v.hi.hi.hi.hi.lo v.hi.hi.hi.hi.hi))
  obtain ⟨q,h⟩ := make_real R d
  refine ⟨q,?_,?_⟩
  all_goals
    intros
    rw [h]
    simp [R,lo_cp,hi_cp,sn,(sn (0 : N M)).symm]

theorem double (u v : Real M) :
    ∃ r : Real M, (∀ i : N M, M.mem (cp 0 i).v r.v ↔ M.mem i.v u.v) ∧
      (∀ i : N M, M.mem (cp (S 0) i).v r.v ↔ M.mem i.v v.v) := by
  let R (n : N M) := (lo n = 0 ∧ M.mem (hi n).v u.v) ∨ (lo n = S 0 ∧ M.mem (hi n).v v.v)
  have d : D (base M) (fun x => R (asN M x)) := by
    let n := Num.norm (V.root M)
    exact ((n.lo.eq (Num.const _)).and (n.hi.v.mem (V.const _))).or
      ((n.lo.eq (Num.const _)).and (n.hi.v.mem (V.const _)))
  obtain ⟨q,h⟩ := make_real R d
  refine ⟨q,?_,?_⟩
  all_goals
    intros
    rw [h]
    simp [R,lo_cp,hi_cp,sn,(sn (0 : N M)).symm]

theorem read_track (p : Real M) {q r : Real M} {v : Real (inner p)}
    (e : (inclusion p).real v = q) (k : N M)
    (pack : ∀ n : N M, M.mem (cp k n).v q.v ↔ M.mem n.v r.v) :
    ∃ u, (inclusion p).real u = r := by
  let J := inclusion p
  let I := inner p
  obtain ⟨z,ez⟩ := J.number_surj k
  obtain ⟨u,hu⟩ := make_real (M := I) (fun n => I.mem (cp z n).v v.v)
    (((Num.const z).cp (Num.norm (V.root I))).v.mem (V.const _))
  refine ⟨u, Real.ext (M.ext _ _ fun t => ?_)⟩
  by_cases ht : M.mem t M.omega
  · obtain ⟨n,en⟩ := J.number_surj ⟨t,ht⟩
    have et : t = (J.number n).v := (congrArg N.v en).symm
    rw [et,← pack]
    have old : J.i v.v = q.v := congrArg Real.v e
    have key : cp k (J.number n) = J.number (cp z n) := by rw [J.cp_abs,ez]
    rw [key,← old]
    exact (J.initial.mem n.v u.v).trans ((hu n).trans (J.initial.mem _ _).symm)
  exact ⟨fun h => (ht ((J.real u).sub _ h)).elim,fun h => (ht (r.sub _ h)).elim⟩

end IU4101Chart
