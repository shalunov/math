module
public import StrippedReceiverExact
public import CleanBlockTrimExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenReceiver.Demand.Admission
open MenuNormalization PacketGraft CountablePackets AdjoinedLeaves OrdinaryBlocks
noncomputable section
variable {P : Palette.{u}} {κ m : Cardinal.{u}} {D : Demand P κ m} {M : Bank P κ m}
variable (A : D.Admission M)
local notation "S" => D.graft.gluedSystem
local notation "U" => M.frame.gluedSystem
local notation "s" => SourceCore (D:=D)
local notation "t" => TargetCore (M:=M)

theorem core_onto_blocks (K : SimpleGraph s)
    (hK : IsMaximalBlock ((S).graph.induce s) K) :
    IsMaximalBlock ((U).graph.induce t) (K.map A.coreEmbedding.toEmbedding) := by
  have hP := maximal_from_core s D.removed_leaves K hK
  have hSS : CycleFree (S).incidence := fun _ c hc =>
    M.receiver_no_cycle (c.map A.map.incidenceHom) (hc.map A.map.incidenceHom_injective)
  have hSN (r : Graft.Tags (B:=D.B)) : Nonseparable ((S).piece r) :=
    InternalSparse.SplitCompletion.nonseparable_map _ ((D.pkt r.1).whole r.2)
  have hTN (r : Graft.Tags (B:=M.localB)) : Nonseparable ((U).piece r) :=
    InternalSparse.SplitCompletion.nonseparable_map _ (r.1.tip.Local.whole r.2)
  obtain ⟨r,hr,_⟩ := (InternalSparse.maximal_iff_system_piece _ hSS hSN _).mp hP
  have hOrig : IsMaximalBlock (U).graph ((U).piece (A.map.tag r)) :=
    InternalSparse.nonseparable_piece_maximal U M.receiver_no_cycle _ (hTN _)
  have he : (K.map (incl s)).map A.embedding = (U).piece (A.map.tag r) := by
    rw [hr]
    exact PacketPool.onto_piece_exact A.map A.onto_map r
  have hC : (K.map A.coreEmbedding.toEmbedding).map (incl t) =
      (K.map (incl s)).map A.embedding := by
    rw [SimpleGraph.map_map,SimpleGraph.map_map]
    rfl
  apply maximal_to_core t
  rwa [hC,he]

theorem core_exact_protected
    (hD : ∀ x : s, valency (S).graph x.val = (D.pkt x.val.1).wanted x.val.2.val)
    (hNP : ∀ x : s, x.val.2.val ≠ (D.pkt x.val.1).parent) (x : s)
    (hP : valency ((S).graph.induce s) x ≤ m) :
    FillsStar ((S).graph.induce s) ((U).graph.induce t) A.coreEmbedding x := by
  by_cases hF : valency ((S).graph.induce s) x < ℵ₀
  · have hv := A.core_valency (fun x => A.exact_owned_degree x.val (hNP x) (hD x))
    let _ : Finite (((S).graph.induce s).neighborSet x) := Cardinal.lt_aleph0_iff_finite.mp hF
    exact fillsStar_of_finite _ _ A.coreEmbedding.toHom A.coreEmbedding.injective hv x
  · have hI := le_of_not_gt hF
    have hE := degree_sum (G:=(S).graph) s x
    rw [Cardinal.add_eq_left hI ((removed_fin x.val).le.trans hI)] at hE
    exact A.core_full x (A.fills_owned_star x.val (hNP x) ((hD x).symm.trans_le (hE.symm.trans_le hP)))

#print axioms core_onto_blocks
#print axioms core_exact_protected
end
end IU.Root.BlockIncidence.OpenReceiver.Demand.Admission
