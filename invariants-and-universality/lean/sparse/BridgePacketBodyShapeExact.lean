module
public import ForestMenuCoverExact
public import StrippedReceiverExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.ForestMenus
open OrdinaryBlocks MenuNormalization OpenMenu
noncomputable section
variable {κ b : Cardinal.{u}}

abbrev BridgePacket (κ b : Cardinal.{u}) := Packet bridgePalette κ 2 b
variable (A : BridgePacket κ b)

theorem two_members (t : A.tags) : Cardinal.mk (A.sys.members t) = 2 := by
  have h := A.palette t
  change Cardinal.mk (A.sys.piece t).support ≤ 2 at h
  obtain ⟨x,y,hxy⟩ := (A.whole t).hasEdge
  rw [A.clears t,support_pair hxy h,pair_size hxy.ne]

theorem members_pair {x y : A.points} {t : A.tags} (h : (A.sys.piece t).Adj x y) :
    A.sys.members t = {x,y} := by
  apply (A.clears t).trans
  exact support_pair h (A.palette t)

theorem ext_neighbor_unique {x y : A.points}
    (hx : A.sys.graph.Adj A.parent x) (hy : A.sys.graph.Adj A.parent y) : x = y :=
  OpenReceiver.packet_parent_leaf A (two_members A A.first) hx hy

theorem exists_root_neighbor : ∃ x, A.sys.graph.Adj A.parent x := by
  obtain ⟨x,hx⟩ := (A.clears A.first ▸ (A.parentOnly A.first).mpr rfl :
    A.parent ∈ (A.sys.piece A.first).support)
  exact ⟨x,A.sys.piece_le _ hx⟩

def bodySet : Set A.points := {x | x ≠ A.parent}
def bodyGraph : SimpleGraph (bodySet A) := A.sys.graph.induce (bodySet A)
def bodyRoot : bodySet A := ⟨(exists_root_neighbor A).choose,(exists_root_neighbor A).choose_spec.ne.symm⟩

theorem bodyRoot_adj : A.sys.graph.Adj A.parent (bodyRoot A).val :=
  (exists_root_neighbor A).choose_spec

theorem body_leaves : AdjoinedLeaves.LeafOutside (G:=A.sys.graph) (bodySet A) := by
  intro z hz x y hx hy
  have he : z = A.parent := by simpa [bodySet] using hz
  subst z
  exact ext_neighbor_unique A hx hy

theorem packet_cycleFree : CycleFree A.sys.graph := by
  intro x p hp
  obtain ⟨t,ht⟩ := InternalSparse.cycle_stays_in_piece A.sys A.acyclic p hp
  obtain ⟨y,hY⟩ := p.edges.exists_mem_of_ne_nil (by simp [hp.not_nil])
  have hn : p.edges.Nodup := hp.isTrail.edges_nodup
  have sub : ∀ z ∈ p.edges, z = y := by
    intro z hz
    have hA := ht y hY
    have hB := ht z hz
    induction y using Sym2.inductionOn with
    | hf a b =>
      induction z using Sym2.inductionOn with
      | hf c d => exact edges_same hA hB (A.palette t)
  have hL : p.edges.length ≤ 1 := by
    cases he : p.edges with
    | nil => simp
    | cons a tail =>
      cases tail with
      | nil => simp
      | cons c tail =>
        have ha := sub a (he ▸ List.mem_cons_self)
        have hc := sub c (he ▸ List.mem_cons_of_mem a List.mem_cons_self)
        rw [he] at hn
        exact (List.nodup_cons.mp hn).1 ((ha.trans hc.symm).symm ▸ List.mem_cons_self) |>.elim
  have hM := hp.isCircuit.three_le_length
  rw [Walk.length_edges] at hL
  omega

theorem body_connected : (bodyGraph A).Preconnected := by
  intro x y
  have hr := A.sys.graphReach_of_incidence A.whole A.clears (A.connected (.inl x.val) (.inl y.val))
  obtain ⟨p,hp,_⟩ := hr.exists_path_of_dist
  exact ⟨p.induce (bodySet A) (AdjoinedLeaves.path_stays (bodySet A) (body_leaves A) p hp x.property y.property)⟩

theorem body_acyclic : CycleFree (bodyGraph A) :=
  ForestHost.induced_cycleFree (packet_cycleFree A) ⟨⟨Subtype.val,Subtype.val_injective⟩,Iff.rfl⟩

#print axioms body_connected
#print axioms body_acyclic
end
end IU.Root.BlockIncidence.ForestMenus
