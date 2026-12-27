import IU4101ChartGround
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101LimitMarkerDigits IU4101BottomWords IU4101BottomRecords IU4101RawNameCircuit IU4101CanonicalBottomBank IU4101CanonicalBottomMatches IU4101BottomBoard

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


theorem ground_agreement (act : Actual s h D₀) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X) (k l : N M) :
    SameView (bookOf s h) d t s.z k l ↔ item (bookOf s h) d s.z k = item (bookOf s h) t s.z l := by
  let r := rankIndex s.P s.z
  have ar : active s.P r := (rank_index_actual s.za).2
  have er : rank s.P.I r = s.z := (rank_index_actual s.za).1
  have e := ground_entry s ar (er.symm ▸ s.zero) hd ht
  have p := (bottom_view_exact (P:=s.P) (D:=d) act.raw r k).2
  have q := (bottom_view_exact (P:=s.P) (D:=t) act.raw r l).2
  rw [er] at e p q
  unfold r at p q e
  rw [ground_item s h act]
  dsimp only [SameView,width,IU4101Fusion.letter,term,bookOf,lowerView,valueAt]
  simp only [ite_eq_left s.zero,p.1,p.2.1,q.1,q.2.1,payload_cross s h act]
  constructor
  · rintro ⟨lab,len,hit⟩
    refine ⟨(IU4101Lock.pair_split lab).1,len,?_⟩
    intro j lt
    have eq := hit j lt
    rw [p.2.2 j lt,q.2.2 j (len ▸ lt)] at eq
    exact (e _ _).mp eq
  rintro ⟨lab,len,eq⟩
  refine ⟨by rw [lab,len],len,?_⟩
  intro j lt
  rw [p.2.2 j lt,q.2.2 j (len ▸ lt)]
  exact (e _ _).mpr (eq j lt)

def pathSlot (s : Setting M) (d : M.obj) (r k n : N M) :=
  asN M (address s.L s.W (rank s.P.I r) (rankedBranch s.P s.L s.W s.B s.C s.E d r k) n)

theorem limit_item (act : Actual s h D₀) (hr : Lim s r) (d t : M.obj) (k l : N M) :
    item (bookOf s h) d (rank s.P.I r) k = item (bookOf s h) t (rank s.P.I r) l ↔
      ∀ n : N M, item (bookOf s h) d (rank s.P.I (rungIndex s.P s.L r n)) (pathSlot s d r k n) =
        item (bookOf s h) t (rank s.P.I (rungIndex s.P s.L r n)) (pathSlot s t r l n) := by
  have prep := prepared_mem _ (native_data s h act).2
  refine (limit_test s (active_mem hr.1) hr.2 (prep d) (prep t) k l).trans ?_
  have path (d : M.obj) (j : N M) :
      rawPath (rank s.P.I r) (prepared (bookOf s h) d) j = rankedBranch s.P s.L s.W s.B s.C s.E d r j := by
    have e := (canonical_limit_paths (P:=s.P) (T:=s.T) (B:=s.B) (C:=s.C) (E:=s.E) (D:=d)
      act.raw h.table s.trees s.zero s.allocation (active_mem hr.1) hr.2).1 j
    rwa [rank_index_read hr.1] at e
  rw [path,path]
  refine forall_congr' (fun n => ?_)
  have e := rung_read s.trees.ladders (IU4101Lock.rung_info s hr.1 hr.2 n).2
  rw [e]
  rfl

end IU4101Chart
