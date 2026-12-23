module
public import MenuNormalizationExact
public import MenuCutExact
public import MenuTailExact

@[expose] public section
open scoped Cardinal
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenMenu
open Unfold OrdinaryBlocks MenuNormalization MenuCut PacketCut PacketJoin CountablePackets
open IU.ValencyUpper
noncomputable section

/-- An actual open block packet, with its external parent and exit weights
separate from the cardinal degree in the finite-path piece. All carriers
are coded at the same cardinal b; no quotient by isomorphism is needed. -/
structure Packet (P : Palette.{u}) (κ m b : Cardinal.{u}) where
  points : Set b.ord.ToType
  tags : Set b.ord.ToType
  sys : System points tags
  parent : points
  first : tags
  exit : points → Option (DegreeCode κ)
  connected : sys.incidence.Preconnected
  acyclic : CycleFree sys.incidence
  whole : ∀ t, Nonseparable (sys.piece t)
  clears : ∀ t, sys.members t = (sys.piece t).support
  palette : ∀ t, P.allowed _ ((sys.piece t).induce (sys.piece t).support)
  parentOnly : ∀ t, parent ∈ sys.members t ↔ t = first
  parentBelow : valency sys.graph parent < b
  parentLabel : exit parent = none
  exitAbove : ∀ x d, exit x = some d → b ≤ d.value
  exitTerminal : ∀ x d, exit x = some d →
    outgoingWeight sys (incoming (root := parent) (hConn := connected)) x = 0
  insideBelow : ∀ x, x ≠ parent → exit x = none →
    outgoingWeight sys (incoming (root := parent) (hConn := connected)) x < b
  finiteCut : m < ℵ₀ → ∀ t, Cardinal.mk (sys.members t) ≤ m
  legal : ∀ t x, x ∈ sys.members t → x ≠ parent →
    let d := (exit x).elim (valency sys.graph x) DegreeCode.value
    Cardinal.mk (sys.members t) ≤ max m d ∧ (m < d → valency (sys.piece t) x < d)

namespace Packet
variable {P : Palette.{u}} {κ m b : Cardinal.{u}}
variable (A : Packet P κ m b)

def inTag (x : A.points) : Option A.tags := incoming (root := A.parent) (hConn := A.connected) x

def wanted (x : A.points) : Cardinal.{u} :=
  (A.exit x).elim (valency A.sys.graph x) DegreeCode.value

def q (x : A.points) : Cardinal.{u} :=
  (A.exit x).elim (outgoingWeight A.sys A.inTag x) DegreeCode.value

theorem point_bound : Cardinal.mk A.points ≤ b :=
  (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b)

theorem tag_bound : Cardinal.mk A.tags ≤ b :=
  (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b)

theorem wanted_lt {x : A.points} (hb : b < κ) : A.wanted x < κ := by
  unfold wanted
  cases h : A.exit x with
  | none =>
    have hn : valency A.sys.graph x ≤ b :=
      (Cardinal.mk_subtype_le _).trans A.point_bound
    exact hn.trans_lt hb
  | some d => exact d.value_lt

theorem internal_is_protected_of_m_lt_b (hm : m < b) {x : A.points}
    (hx : A.wanted x ≤ m) : A.exit x = none := by
  cases h : A.exit x with
  | none => rfl
  | some d =>
    have hD : A.wanted x = d.value := by simp [wanted,h]
    exact (hm.not_ge ((A.exitAbove x d h).trans (hD ▸ hx))).elim

theorem root_leaf_tag {t : A.tags} :
    (FullOrientation A.sys A.parent A.connected).R (.inl A.parent) (.inr t) ↔ t = A.first := by
  constructor
  · intro h
    exact (A.parentOnly t).mp (actual_wrapper_adj _ _ _ h)
  · rintro rfl
    have ha := A.sys.pointPiece ((A.parentOnly A.first).mpr rfl)
    rcases full_root_edge_direction A.sys.incidence (.inl A.parent) A.connected A.acyclic ha with h|h
    · exact h
    · have hBad := (FullOrientation A.sys A.parent A.connected).raises h
      have he : (choosePath A.connected (.inl A.parent) (.inl A.parent)).val = .nil :=
        A.acyclic.unique_walk_path _ _ (choosePath A.connected _ _).property Walk.IsPath.nil
      rw [root_rank_path_length,root_rank_path_length,he] at hBad
      exact (Nat.not_lt_zero _ hBad).elim

/-- Incidence, actual whole blocks, exit tags, and the remaining outward
weight all move together. Low-star exhaustion is not inferred from
infinite cardinal degree equality. The external parent's star is exempt. -/
structure Emb (B : Packet P κ m b) where
  map : A.sys.Map B.sys
  onto : OntoMembers map
  root : map.point A.parent = B.parent
  labels : ∀ x, B.exit (map.point x) = A.exit x
  weights : ∀ x, x ≠ A.parent → B.q (map.point x) = A.q x
  full : ∀ x, x ≠ A.parent → A.wanted x ≤ m → FillsStar A.sys.graph B.sys.graph map.point x

variable {A}
variable {B D : Packet P κ m b}

theorem Emb.first (f : A.Emb B) : f.map.tag A.first = B.first := by
  apply (B.parentOnly _).mp
  rw [← f.root]
  exact f.map.mapMem ((A.parentOnly _).mpr rfl)

theorem Emb.outside (f : A.Emb B) {x : A.points} (hx : x ≠ A.parent) :
    f.map.point x ≠ B.parent :=
  fun he => hx (f.map.point.injective (he.trans f.root.symm))

theorem Emb.incoming (f : A.Emb B) (x : A.points) :
    B.inTag (f.map.point x) = (A.inTag x).map f.map.tag := by
  have h := incoming_respects_rooted_map f.map A.parent A.connected
    B.connected B.acyclic x
  simpa only [Packet.inTag,f.root] using h

theorem Emb.wanted (f : A.Emb B) {x : A.points} (hx : x ≠ A.parent) :
    B.wanted (f.map.point x) = A.wanted x := by
  cases he : A.exit x with
  | some d => simp [Packet.wanted, f.labels x,he]
  | none =>
    have ht : B.exit (f.map.point x) = none := (f.labels x).trans he
    have hw := f.weights x hx
    simp only [Packet.q,he,ht,Option.elim_none] at hw
    unfold Packet.wanted
    rw [ht,he]
    exact (degree_of_recovered_weights f.map f.onto A.inTag B.inTag B.acyclic x
      (f.incoming x) hw.symm).symm


def mapId (S : System V J) : S.Map S where
  point := Function.Embedding.refl V
  tag := Function.Embedding.refl J
  mapMem := id
  mapEdge := id
  reflectEdge := fun _ _ h => h

def mapComp {X J Y K Z L : Type u} {S : System X J} {T : System Y K} {U : System Z L}
    (a : S.Map T) (d : T.Map U) : S.Map U where
  point := a.point.trans d.point
  tag := a.tag.trans d.tag
  mapMem := fun h => d.mapMem (a.mapMem h)
  mapEdge := fun h => d.mapEdge (a.mapEdge h)
  reflectEdge := fun hx hy h => a.reflectEdge hx hy (d.reflectEdge (a.mapMem hx) (a.mapMem hy) h)

theorem mapComp_onto {X J Y K Z L : Type u} {S : System X J} {T : System Y K} {U : System Z L}
    (a : S.Map T) (d : T.Map U) (h₁ : OntoMembers a) (h₂ : OntoMembers d) :
    OntoMembers (mapComp a d) := fun t => by
  change U.members (d.tag (a.tag t)) = (fun x => d.point (a.point x)) '' S.members t
  rw [h₂ (a.tag t),h₁ t,Set.image_image]

def Emb.refl (A : Packet P κ m b) : A.Emb A where
  map := mapId A.sys
  onto := fun t => (Set.image_id' (s := A.sys.members t)).symm
  root := rfl
  labels := fun _ => rfl
  weights := fun _ _ => rfl
  full := fun _ _ _ => Set.image_id' _

def Emb.comp (f : A.Emb B) (g : B.Emb D) : A.Emb D where
  map := mapComp f.map g.map
  onto := mapComp_onto f.map g.map f.onto g.onto
  root := (congrArg g.map.point f.root).trans g.root
  labels := fun x => (g.labels (f.map.point x)).trans (f.labels x)
  weights := fun x hx => (g.weights (f.map.point x) (f.outside hx)).trans (f.weights x hx)
  full := by
    intro x hN hL
    change (fun y => g.map.point (f.map.point y)) '' A.sys.graph.neighborSet x =
      D.sys.graph.neighborSet (g.map.point (f.map.point x))
    rw [← Set.image_image,f.full x hN hL,g.full _ (f.outside hN) ((f.wanted hN).trans_le hL)]

instance : Preorder (Packet P κ m b) where
  le S T := Nonempty (S.Emb T)
  le_refl S := ⟨Emb.refl S⟩
  le_trans X Y Z h₁ h₂ :=
    ⟨h₁.some.comp h₂.some⟩

#print axioms Emb.incoming
#print axioms Emb.wanted
#print axioms Emb.comp

end Packet

end
end IU.Root.BlockIncidence.OpenMenu
