import IU4101ChartBottom
open IU4101NumericBorelTrace IU4101CanonicalUpperBorel IU4101InternalEnumeration IU4101FirstAlphabetBorel IU4101OrdinalWords
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101LimitMarkerDigits IU4101LimitLocation
open IU4101PhysicalConeAction IU4101ActualAddressDepth
open IU4101LimitEndpointPlacement IU4101CanonicalLimitPacket IU4101CanonicalRawPoint
open IU4101BottomBoard IU4101CanonicalBottomBank IU4101RawCoordinates IU4101PhysicalLabelWord
open IU4101FirstSuccessorRestriction IU4101RankLabelledDemands IU4101PhysicalLookupJoin IU4101PhysicalRecordRestriction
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


def lower (s : Setting M) (h : Batch M) (d : M.obj) (r k : N M) :=
  if IU4102.void (rank s.P.I r) then bottomView (Aligned h.p) s.z d r k
  else if IU4102.lim (rank s.P.I r) then limitPrint s d r k
  else cp (physicalLabel (physical s d r k)) (physicalWord s.P (physical s d r k))

theorem lower_graph (a : Actual s h D₀) : Fun s (fun d q => lower s h d (lo q) (hi q)) := by
  have z := Presented.static s.P s.basis (B:=fun q => IU4102.void (rank s.P.I (lo q)))
    (fun q => zero_code (rank_code (V.const _) q.lo))
  have l := Presented.static s.P s.basis (B:=fun q => IU4102.lim (rank s.P.I (lo q)))
    (fun q => IU4101RawCoordinates.limit_code (rank_code (V.const _) q.lo))
  have p := map (physical_graph s) (fun q => cp (physicalLabel q) (physicalWord s.P q))
    (fun q => (label_code q).cp (IU4101PhysicalLabelWord.word_code s.P q))
  exact Graph.ite s.P z (bottomView_graph s h a) (Graph.ite s.P l (limitPrint_graph s) p)

theorem lower_exact (ar : active s.P r) (d : M.obj) (k : N M) :
    lower s h d r k = term (bookOf s h) d (rank s.P.I r) k := by
  dsimp only [lower,term,bookOf,lowerView]
  rw [rank_index_read ar]
  split
  · next zero => rw [IU4103.emptyEq s.P.H zero s.zero]
  next nz =>
    split
    · next li => exact limitPrint_exact s ⟨ar,li⟩ d k
    next nl =>
      obtain ⟨i,pr⟩ : ∃ i, IU4102.succ i (rank s.P.I r) := Classical.byContradiction fun bad => nl ⟨nz,bad⟩
      rw [physical_exact s ar pr]

def edge (s : Setting M) (h : Batch M) (d : M.obj) (q : N M) :=
  let u := physical s d (lo q) (lo (hi q))
  let v := lower s h d (beforeRank s.P (lo q)) (lo (hi (hi q)))
  let w := restriction s.P s.T s.B s.C s.E d (withTests u (hi v))
  bit h.table (edgeWord (lo q) (lo v) w) = 1

theorem edge_graph (a : Actual s h D₀) : Test s (edge s h) := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have u := Graph.pull (physical_graph s) (g:=fun q => cp (lo q) (lo (hi q))) (fun q => q.lo.cp q.hi.lo)
  have v := Graph.pull (lower_graph s h a) (g:=fun q => cp (beforeRank s.P (lo q)) (lo (hi (hi q))))
    (fun q => (before_rank_code s.P q.lo).cp q.hi.hi.lo)
  have w := Graph.after (binary u v (fun i j => withTests i (hi j)) (fun i j => with_tests_code i j.hi))
    (restriction_borel s.basis diag s.tower s.trees.ladders s.trees.height)
  have z := pair (static s.P s.basis (f:=lo) (fun q => q.lo)) (pair v w)
  have c := Presented.static s.P s.basis (B:=fun q => bit h.table (edgeWord (lo q) (lo (lo (hi q))) (hi (hi q))) = 1)
    (fun q => ((RV.const h.table).bit.call
      (field_word_code q.lo q.hi.lo.lo.lo q.hi.lo.lo.hi q.hi.hi.lo q.hi.hi.hi)).eq (Num.const 1))
  exact (compose z c).congr (fun _ _ _ => by simp only [edge,lo_cp,hi_cp])

end IU4101Chart
