module
public import DummyRootedMapExact
public import AnchoredOrientationExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.WholeStar.CompleteBody
open OpenMenu PacketGraft MenuNormalization IU.ValencyUpper OrdinaryBlocks CountablePackets
open PacketCut PacketJoin MenuCut ActualVariableCut VariableSourcePacket AnchoredOrientation
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}} (A : Packet P κ m b)
local notation "F₀" => closedSystem A
local notation "G₀" => augmentGraph A
local notation "U₀" => rootedSystem A

abbrev dummyTag := ArtificialSource.leafTag (F₀).graph (augmentRoot A)
abbrev rootConn := ArtificialSource.inc_conn (F₀).graph (augmentRoot A) (connected A)
abbrev rootFree : CycleFree (U₀).incidence := OrdinaryBlocks.incidence_cycleFree (G₀)

theorem image_parent_is (x : A.points) :
    (rootedImage A).point x = some ((embed A).point x) := rootedImage_points A x

theorem originalParent_mem_dummy : (rootedImage A).point A.parent ∈ (U₀).members (dummyTag A) := by
  rw [rootedImage_points,ArtificialSource.leaf_support]
  exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

theorem original_tag_ne_dummy (t : A.tags) : (rootedImage A).tag t ≠ dummyTag A := by
  intro he
  have hn := ArtificialSource.leaf_root_mem (F₀).graph (augmentRoot A)
  have hx : none ∈ (rootedImage A).point '' A.sys.members t := by
    rw [← rootedImage_onto A t,he]
    exact hn
  obtain ⟨y,_,hy⟩ := hx
  rw [rootedImage_points] at hy
  cases hy

def externalTail :
    (U₀).incidence.Walk ((rootedImage A).incidenceHom (.inl A.parent)) (.inl none) :=
  .cons ((U₀).pointPiece (originalParent_mem_dummy A))
    (.cons ((U₀).pointPiece (ArtificialSource.leaf_root_mem (F₀).graph (augmentRoot A))).symm .nil)

theorem externalTail_path : (externalTail A).IsPath := by
  rw [Walk.isPath_def]
  change [Sum.inl ((rootedImage A).point A.parent),Sum.inr (dummyTag A),Sum.inl none].Nodup
  simp [rootedImage_points]

theorem externalTail_outside (z : A.points ⊕ A.tags) :
    (rootedImage A).incidenceHom z ∉ (externalTail A).support.tail := by
  change ((rootedImage A).incidenceHom z) ∉ [Sum.inr (dummyTag A),Sum.inl none]
  rcases z with x|t
  · have he : (rootedImage A).incidenceHom (.inl x) = .inl (some ((embed A).point x)) :=
      congrArg Sum.inl (rootedImage_points A x)
    simp [he]
  · have he : (rootedImage A).incidenceHom (.inr t) = .inr ((rootedImage A).tag t) := rfl
    simp [he,original_tag_ne_dummy A t]

theorem image_orient {x y : A.points ⊕ A.tags} (h : (FullOrientation A.sys A.parent A.connected).R x y) :
    (FullOrientation (U₀) none (rootConn A)).R ((rootedImage A).incidenceHom x)
      ((rootedImage A).incidenceHom y) :=
  rooted_edge_offset (rootedImage A) A.parent none A.connected (rootConn A) (rootFree A)
    (externalTail A) (externalTail_path A) (externalTail_outside A) h

theorem dummy_to_parent :
    (FullOrientation (U₀) none (rootConn A)).R (.inr (dummyTag A))
      (.inl ((rootedImage A).point A.parent)) := by
  rcases full_root_edge_direction (U₀).incidence (.inl none) (rootConn A) (rootFree A)
    ((U₀).pointPiece (originalParent_mem_dummy A)).symm with h|h
  · exact h
  · have he := (FullOrientation (U₀) none (rootConn A)).unique h (rootedBridge A).forward
    have hh := Sum.inl.inj he
    rw [rootedImage_points] at hh
    cases hh

theorem root_path_in_start {k : Cardinal.{u}} (hm : m < k) (hM : ℵ₀ ≤ m) (hB : ℵ₀ ≤ b)
    (hC : ∀ t, Cardinal.mk (A.sys.members t) ≤ m) :
    Relation.ReflTransGen (cutBelow (U₀) none (rootConn A) k).R (.inl none)
      (.inl ((rootedImage A).point A.parent)) ∧
    Relation.ReflTransGen (cutBelow (U₀) none (rootConn A) k).R (.inl none)
      (.inr ((rootedImage A).tag A.first)) := by
  let R := rootedBridge A
  have low (x : Option (complete A).Points) : childWeight (U₀) none (rootConn A) x ≤
      valency (U₀).graph x :=
    child_weight_below_degree _ _ _ (fun {p q u v} h k =>
      InternalSparse.tag_unique (U₀) (rootFree A) h.ne
        ((U₀).supported h).1 ((U₀).supported h).2 ((U₀).supported k).1 ((U₀).supported k).2) _
  have hN : childWeight (U₀) none (rootConn A) none < k :=
    (low none).trans_lt (R.degree.symm ▸ (Cardinal.one_lt_aleph0.trans_le hM).trans hm)
  have hP : childWeight (U₀) none (rootConn A) ((rootedImage A).point A.parent) < k := by
    refine (low _).trans_lt ?_
    rw [rootedImage_points,OrdinaryBlocks.system_graph]
    exact (old_parent_low A hM hB hC).trans_lt hm
  have hQ : (cutBelow (U₀) none (rootConn A) k).R (.inl none) (.inr (dummyTag A)) :=
    ⟨hN,R.forward.2⟩
  have hD : (cutBelow (U₀) none (rootConn A) k).R (.inr (dummyTag A))
      (.inl ((rootedImage A).point A.parent)) :=
    ⟨trivial,(dummy_to_parent A).2⟩
  have e := (Relation.ReflTransGen.single hQ).tail hD
  have hf := image_orient A ((A.root_leaf_tag).mpr rfl)
  exact ⟨e,e.tail ⟨hP,hf.2⟩⟩

#print axioms image_orient
#print axioms root_path_in_start
end
end IU.Root.BlockIncidence.WholeStar.CompleteBody
