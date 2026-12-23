module
public import DummyOrientationExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.CompleteBody
open OpenMenu PacketGraft MenuNormalization IU.ValencyUpper OrdinaryBlocks CountablePackets
open PacketCut PacketJoin MenuCut
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}} (A : Packet P κ m b)
local notation "F₀" => closedSystem A
local notation "G₀" => augmentGraph A
local notation "U₀" => rootedSystem A

def completeMap : (F₀).Map (U₀) :=
  exactPieceMap (toRooted A) (acyclic A) (whole_glued A) (clears_glued A)
    (fun _ => rfl) (toRooted_pieces A)

theorem completeMap_onto : OntoMembers (completeMap A) :=
  exactPieceMap_onto (toRooted A) (acyclic A) (whole_glued A) (clears_glued A)
    (fun _ => rfl) (toRooted_pieces A)

theorem rootedImage_factor_point (x : A.points) :
    (rootedImage A).point x = (completeMap A).point ((embed A).point x) := rfl

theorem rootedImage_factor_tag (t : A.tags) :
    (rootedImage A).tag t = (completeMap A).tag ⟨none,t⟩ := rfl

theorem all_complete_tags (t : (OrdinaryBlocks.Tag (G₀))) (ht : t ≠ dummyTag A) :
    ∃ j : Graft.Tags (B:=B A), t = (completeMap A).tag j := by
  obtain ⟨x,y,h⟩ := (piece_nonseparable (G₀) t).hasEdge
  have oldOnly : ∀ x ∈ (U₀).members t, ∃ v, x = some v := by
    intro x hx
    cases x with
    | none => exact (ht (ArtificialSource.leaf_tag_unique (F₀).graph (augmentRoot A) t hx)).elim
    | some x => exact ⟨x,rfl⟩
  obtain ⟨x,rfl⟩ := oldOnly x h.left_mem_support
  obtain ⟨y,rfl⟩ := oldOnly y h.right_mem_support
  have hF : (F₀).graph.Adj x y := piece_le (G₀) t h
  obtain ⟨j,hj⟩ := iSup_adj.mp hF
  have hJ := (completeMap A).mapEdge hj
  change ((U₀).piece ((completeMap A).tag j)).Adj (some x) (some y) at hJ
  exact ⟨j,InternalSparse.tag_unique (U₀) (rootFree A) h.ne
    ((U₀).supported h).1 ((U₀).supported h).2 ((U₀).supported hJ).1 ((U₀).supported hJ).2⟩

theorem high_child_not_old {x : A.points} {d : DegreeCode κ} (hE : A.exit x = some d)
    {t : A.tags} (hf : (FullOrientation (U₀) none (rootConn A)).R
      (.inl ((rootedImage A).point x)) (.inr ((rootedImage A).tag t))) : False := by
  have hv : (rootedImage A).point x ∈ (U₀).members ((rootedImage A).tag t) :=
    actual_wrapper_adj _ _ _ hf
  have hO := rootedImage_onto A t
  rw [hO] at hv
  obtain ⟨z,hz,hX⟩ := hv
  have hx : x ∈ A.sys.members t := (rootedImage A).point.injective hX ▸ hz
  rcases full_root_edge_direction A.sys.incidence (.inl A.parent) A.connected A.acyclic
    (A.sys.pointPiece hx) with h|h
  · exact A.no_forward_exit h hE
  · have h' := image_orient A h
    have hr := (FullOrientation (U₀) none (rootConn A)).raises h'
    have hs := (FullOrientation (U₀) none (rootConn A)).raises hf
    change (FullOrientation (U₀) none (rootConn A)).rank (.inr ((rootedImage A).tag t)) <
      (FullOrientation (U₀) none (rootConn A)).rank (.inl ((rootedImage A).point x)) at hr
    omega

theorem high_child_tag_leaf {x : A.points} {d : DegreeCode κ} (hE : A.exit x = some d)
    {t : OrdinaryBlocks.Tag (G₀)} (hf : (FullOrientation (U₀) none (rootConn A)).R
      (.inl ((rootedImage A).point x)) (.inr t)) :
    ∃ w : Leaf A, t = (completeMap A).tag ⟨some w,BridgePacket.tag⟩ := by
  have hd : t ≠ dummyTag A := by
    intro h
    have hx : (rootedImage A).point x ∈ (U₀).members t := actual_wrapper_adj _ _ _ hf
    rw [h,ArtificialSource.leaf_support,rootedImage_points] at hx
    have hh := (Set.mem_insert_iff.mp hx).resolve_left (Option.some_ne_none _)
    have he : x = A.parent := (embed A).point.injective
      (Option.some.inj (Set.mem_singleton_iff.mp hh))
    rw [he,A.parentLabel] at hE
    cases hE
  obtain ⟨⟨i,a⟩,he⟩ := all_complete_tags A t hd
  cases i with
  | none =>
    let s : A.tags := a
    have hh : t = (rootedImage A).tag s := he.trans (rootedImage_factor_tag A s).symm
    exact (high_child_not_old A hE (hh ▸ hf)).elim
  | some w =>
    have hT : a = BridgePacket.tag := by
      cases a
      rfl
    exact ⟨w,hT ▸ he⟩

#print axioms high_child_tag_leaf
end
end IU.Root.BlockIncidence.WholeStar.CompleteBody
