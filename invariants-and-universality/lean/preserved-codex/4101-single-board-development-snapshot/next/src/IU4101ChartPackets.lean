import IU4101ChartWalk
open IU4101NumericBorelTrace IU4101CanonicalUpperBorel IU4101InternalEnumeration IU4101FirstAlphabetBorel IU4101OrdinalWords
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101LimitMarkerDigits IU4101LimitLocation
open IU4101PhysicalConeAction IU4101ActualAddressDepth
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


def physical (s : Setting M) (d : M.obj) (r k : N M) :=
  let i := rank s.P.I r
  if ∃ u, Owns s.P.a s.L i u then
    walk s d (slotWord s.W i k) (rankIndex s.P (owner s.P.a s.L i)) (S (depth s.P.a s.L i))
  else pack s d r k (noParent M)

theorem physical_graph : Fun s (fun d q => physical s d (lo q) (hi q)) := by
  let i := fun q => rank s.P.I (lo q)
  have c : ObjectCode i := fun q => rank_code (V.const _) q.lo
  have g := Presented.static s.P s.basis (B:=fun q => ∃ u, Owns s.P.a s.L (i q) u)
    (fun {Γ} {A} {q} dq => IU823FO.D.ex (r:=fun t u => Owns s.P.a s.L (i (q t)) u)
      (owns_code s.P.a s.L (c dq).up (V.last A)))
  have a := walk_graph s (p:=fun q => slotWord s.W (i q) (hi q))
    (u:=fun q => rankIndex s.P (owner s.P.a s.L (i q))) (n:=fun q => S (depth s.P.a s.L (i q)))
    (fun q => slot_word_code s.W (c q) q.hi)
    (fun q => rank_index_code s.P (owner_code s.P.a s.L (c q))) (fun q => (depth_code s.P.a s.L (c q)).s)
  exact Graph.ite s.P g a (pack_graph (static s.P s.basis (f:=lo) (fun q => q.lo))
    (static s.P s.basis (f:=hi) (fun q => q.hi))
    (static s.P s.basis (f:=fun _ => noParent M) (fun _ => Num.const _)))

theorem physical_exact (ar : active s.P r) {v : M.obj} (pr : IU4102.succ v (rank s.P.I r)) (d : M.obj) (k : N M) :
    physical s d r k = allPacket s.P s.L s.W s.B s.C s.E d (rank s.P.I r) k := by
  dsimp only [physical,allPacket]
  split
  · next h =>
      obtain ⟨u,ua,j,rel⟩ := h
      rw [owner_read s.trees ua rel]
      apply walk_exact s (rank_index_actual ua).2
      rw [(rank_index_actual ua).1]
      exact (IU4103.typed s.trees.ladders.1 rel.choose_spec.1).1.2
  rw [rank_index_read ar]
  exact pack_exact ⟨(before_rank_actual ar s.trees.height pr).2,ar⟩ d _ _

end IU4101Chart
