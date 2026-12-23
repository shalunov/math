module
public import ExactPieceMap

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.CompleteBody
open OpenMenu PacketGraft MenuGraft MenuNormalization IU.ValencyUpper OrdinaryBlocks CountablePackets
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}} (A : Packet P κ m b)
variable {W J : Type u} {T : System W J} (f : (complete A).gluedSystem.graph ↪g T.graph)
variable (clearT : ∀ t, T.members t = (T.piece t).support)
variable (pieces : ∀ t, ∃ j, T.piece j =
  ((complete A).gluedSystem.piece t).map f.toEmbedding)
variable (hD : PreservesValency (complete A).gluedSystem.graph T.graph f)
variable (hF : ∀ x, valency (complete A).gluedSystem.graph x ≤ m →
  FillsStar (complete A).gluedSystem.graph T.graph f x)
variable (hB : ℵ₀ ≤ b)

def imageMap : A.sys.Map T :=
  Packet.mapComp (embed A) (exactPieceMap f (acyclic A) (whole_glued A) (clears_glued A) clearT pieces)

theorem imageMap_onto : OntoMembers (imageMap A f clearT pieces) :=
  Packet.mapComp_onto _ _ (embed_onto A)
    (exactPieceMap_onto f (acyclic A) (whole_glued A) (clears_glued A) clearT pieces)

include hD hB in
theorem imageMap_degree (x : A.points) :
    valency T.graph ((imageMap A f clearT pieces).point x) = A.wanted x :=
  (hD ((embed A).point x)).symm.trans (degree_at_old A hB x)

include hF hB in
theorem imageMap_fills (hm : m < b) (x : A.points) (hx : A.wanted x ≤ m) :
    FillsStar A.sys.graph T.graph (imageMap A f clearT pieces).point x := by
  have hG := whole_at_old_closed A (A.internal_is_protected_of_m_lt_b hm hx)
  have hR := hF ((embed A).point x) ((degree_at_old A hB x).trans_le hx)
  unfold FillsStar at hG hR ⊢
  exact (Set.image_image f (embed A).point _).symm.trans ((congrArg (Set.image f) hG).trans hR)

include hD hF in
def mappedRecut (hm : m < b) (hC : T.incidence.Preconnected) (hT : CycleFree T.incidence)
    (L : ConeCoding.Laws T P κ m) :
    A.Emb (A.readPacket (imageMap A f clearT pieces) (imageMap_onto A f clearT pieces) hC hT L hm hB) :=
  A.recut_of_valency (imageMap A f clearT pieces) (imageMap_onto A f clearT pieces) hC hT L hm hB
    (fun x _ => imageMap_degree A f clearT pieces hD hB x)
    (fun x _ hx => imageMap_fills A f clearT pieces hF hB hm x hx)

#print axioms mappedRecut
end
end IU.Root.BlockIncidence.WholeStar.CompleteBody
