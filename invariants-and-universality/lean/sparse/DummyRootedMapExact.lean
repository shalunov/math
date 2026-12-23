module
public import DummyCompletedPacketExact
public import MappedCompletedPacketRecut

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.CompleteBody
open OpenMenu PacketGraft MenuGraft MenuNormalization IU.ValencyUpper OrdinaryBlocks CountablePackets
open AdjoinedLeaves
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}} (A : Packet P κ m b)
local notation "F₀" => closedSystem A
local notation "G₀" => augmentGraph A
local notation "U₀" => rootedSystem A

def oldIso : (F₀).graph ≃g (G₀).induce ArtificialSource.kept where
  toEquiv := Equiv.ofInjective ArtificialSource.old ArtificialSource.old.injective
  map_rel_iff' := Iff.rfl

def toRooted : (F₀).graph ↪g (U₀).graph where
  toEmbedding := ArtificialSource.old
  map_rel_iff' := by
    intro x y
    rw [OrdinaryBlocks.system_graph]
    rfl

theorem toRooted_code (x : (complete A).Points) : toRooted A x = some x := rfl

theorem toRooted_old_congr : (toRooted A).toEmbedding = ArtificialSource.old := rfl

theorem old_maximal {K : SimpleGraph (complete A).Points} (hK : IsMaximalBlock (F₀).graph K) :
    IsMaximalBlock (G₀) (K.map ArtificialSource.old) := by
  have hm := PacketTheorem.iso_map_max (oldIso A) hK
  have hh := maximal_from_core _ (ArtificialSource.leafOutside (F₀).graph (augmentRoot A)) _ hm
  have he := PacketTheorem.map_comp_eq K (oldIso A).toEmbedding.toEmbedding (incl ArtificialSource.kept)
  rw [he] at hh
  exact hh

theorem toRooted_pieces (t : Graft.Tags (B:=B A)) :
    ∃ j, (U₀).piece j = ((F₀).piece t).map (toRooted A).toEmbedding := by
  rw [toRooted_old_congr]
  have hm : IsMaximalBlock (F₀).graph ((F₀).piece t) :=
    InternalSparse.nonseparable_piece_maximal _ (acyclic A) t (whole_glued A t)
  obtain ⟨j,hj⟩ := (maximal_iff_piece (G₀) _).mp (old_maximal A hm)
  exact ⟨j,hj.symm⟩

def rootedImage : A.sys.Map (U₀) :=
  imageMap A (toRooted A) (fun _ => rfl) (toRooted_pieces A)

theorem rootedImage_onto : OntoMembers (rootedImage A) :=
  imageMap_onto A (toRooted A) (fun _ => rfl) (toRooted_pieces A)

theorem rootedImage_points (x : A.points) : (rootedImage A).point x = some ((embed A).point x) :=
  toRooted_code A ((embed A).point x)

theorem rootedImage_degree (hB : ℵ₀ ≤ b) {x : A.points} (hx : x ≠ A.parent) :
    valency (U₀).graph ((rootedImage A).point x) = A.wanted x := by
  rw [rootedImage_points,OrdinaryBlocks.system_graph]
  exact (old_valency A _ (fun h => hx ((embed A).point.injective h))).trans (degree_at_old A hB x)

theorem rootedImage_fills (hm : m < b) {x : A.points} (hx : x ≠ A.parent) (h : A.wanted x ≤ m) :
    FillsStar A.sys.graph (U₀).graph (rootedImage A).point x := by
  have hg := whole_at_old_closed A (A.internal_is_protected_of_m_lt_b hm h)
  have hf := old_stars A ((embed A).point x) (fun h => hx ((embed A).point.injective h))
  have he : ⇑(rootedImage A).point = fun y => some ((embed A).point y) :=
    funext (rootedImage_points A)
  unfold FillsStar at hg hf ⊢
  rw [he,OrdinaryBlocks.system_graph]
  exact (Set.image_image ArtificialSource.old (embed A).point _).symm.trans
    ((congrArg (Set.image ArtificialSource.old) hg).trans hf)

#print axioms rootedImage_onto
#print axioms rootedImage_degree
#print axioms rootedImage_fills
end
end IU.Root.BlockIncidence.WholeStar.CompleteBody
