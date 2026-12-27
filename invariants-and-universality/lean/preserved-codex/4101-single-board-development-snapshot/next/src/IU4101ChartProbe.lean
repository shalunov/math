import IU4101ChartBranches
open IU4101NumericBorelTrace IU4101CanonicalUpperBorel IU4101InternalEnumeration IU4101FirstAlphabetBorel IU4101OrdinalWords
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101LimitMarkerDigits IU4101LimitLocation
open IU4101PhysicalConeAction IU4101ActualAddressDepth
open IU4101MarkerOwnership IU4101LimitActualDigits IU4101ParentWordLift IU4101LimitAlphabet IU4101LimitMessages IU4101LimitFreeBranch IU4101LimitSlotBorel
open IU4101CanonicalLimitPacket IU4101CanonicalLimitRoster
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


theorem probe_presented (act : Actual s h D₀) : Test s (probe s h) := by
  have z := Presented.static s.P s.basis (B:=fun q => IU4102.void (rank s.P.I (lo q)))
    (fun q => IU4101RawCoordinates.zero_code (rank_code (V.const _) q.lo))
  have l := Presented.static s.P s.basis (B:=fun q => IU4102.lim (rank s.P.I (lo q)))
    (fun q => IU4101RawCoordinates.limit_code (rank_code (V.const _) q.lo))
  have bits := (bottom_bits s h act).pull (f:=hi) (fun q => q.hi)
  have cases := (z.and bits).or (z.neg.and ((ranked_graph s).or (l.neg.and (edge_graph s h act))))
  apply select (s:=s) (G:=fun q => active s.P (lo q)) (fun q => active_code s.P q.lo) cases
  intro d hd q ar
  have src := (IU4103.typed act.graph (legal_read_old act.graph hd)).2
  have e := ((s.basis.single _ _).1.symm.trans
    (physical_leaf s.P s.basis (q:=q) (r:=rank s.P.I (lo q)) ar src)).trans
    (IU4101Lock.signal_exact s h act hd ar _ _ _)
  rw [e]
  dsimp only [IU4101Lock.signal,Lim]
  by_cases zero : IU4102.void (rank s.P.I (lo q))
  · rw [ite_eq_left zero]
    simp only [zero,not_true,false_and,true_and,or_false]
    rw [IU4103.emptyEq s.P.H zero s.zero]
  rw [ite_eq_right zero]
  simp only [zero,false_and,false_or,not_false_eq_true,true_and,ar]
  by_cases li : IU4102.lim (rank s.P.I (lo q))
  · simp only [li,ite_true,not_true,false_and,true_and,or_false]
  simp only [li,ite_false,not_false_eq_true,true_and,false_and,false_or]
  obtain ⟨v,pr⟩ : ∃ v, IU4102.succ v (rank s.P.I (lo q)) :=
    Classical.byContradiction fun bad => li ⟨zero,bad⟩
  dsimp only [edge]
  rw [physical_exact s ar pr,lower_exact s h (before_rank_actual ar s.trees.height pr).2]

theorem chart_borel (act : Actual s h D₀) : IU4101.Borel M.omega s.R s.R (route s h) :=
  route_borel s h act (probe_presented s h act)

theorem chart_inspect (act : Actual s h D₀) :
    IU4102.graph (route s h) (IU4102.el s.P.X) (IU4102.el D₀) ∧
    IU4101.Borel M.omega s.R s.R (route s h) ∧
    ∀ d t u v, IU4102.val (route s h) d u → IU4102.val (route s h) t v → Inspect s h d t u v := by
  have gr := (route_exact s h act).1
  refine ⟨gr,chart_borel s h act,?_⟩
  intro d t u v du tv cut ca
  have hd := (IU4103.typed gr du).1
  have ht := (IU4103.typed gr tv).1
  have eq := route_compare s h act du tv ca
  have hw := (native_data s h act).2
  exact ⟨fun src dst => lost_of_preservation _ hw hd ht ca src (mt eq.mp dst),
    fun src dst => lost_of_reflection _ hw hd ht ca src (eq.mpr dst)⟩

end IU4101Chart
