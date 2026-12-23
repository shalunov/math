module
public import GuestComponentDemandExact
public import LegalBankAssemblyExact
public import PacketRecutExact
public import AllComponentMetricExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenReceiver.LocalHostPacket
open MenuNormalization MenuCut OpenMenu PacketCut PacketJoin CountablePackets OrdinaryBlocks
open IU.ValencyUpper
noncomputable section
variable {P : Palette.{u}} {κ m : Cardinal.{u}} (M : Bank P κ m)
variable {W : Type u} (H : SimpleGraph W)
variable (f : M.frame.gluedSystem.graph ↪g H)
variable (a : M.Address)

local notation "A" => a.tip.Local
local notation "U" => M.frame.gluedSystem
local notation "J" => M.frame.pointIn a
def atPoint (x : (A).points) : W := f (J x)
def hostComponent : H.ConnectedComponent := H.connectedComponentMk (atPoint M H f a (A).parent)
local notation "C" => hostComponent M H f a
abbrev hostSystem := OrdinaryBlocks.system (C).toSimpleGraph
local notation "T" => hostSystem M H f a

def atPointHom : (A).sys.graph →g H where
  toFun := atPoint M H f a
  map_rel' := fun {_ _} h => by
    obtain ⟨b,hb⟩ := iSup_adj.mp h
    exact f.toHom.map_adj (iSup_adj.mpr ⟨⟨a,b⟩,(M.frame.glued_local_edges_exact a b _ _).mpr hb⟩)

def atPointEmbedding : (A).points ↪ (C).supp where
  toFun x := ⟨atPoint M H f a x,by
    have hCon := (A).sys.graphReach_of_incidence (A).whole (A).clears ((A).connected (.inl x) (.inl (A).parent))
    exact ((C).mem_supp_iff _).mpr (ConnectedComponent.eq.mpr (hCon.map (atPointHom M H f a)))⟩
  inj' := fun _ _ h => (J).injective (f.injective (congrArg Subtype.val h))

variable (hMax : ∀ K : SimpleGraph M.frame.Points, IsMaximalBlock M.frame.gluedSystem.graph K →
  IsMaximalBlock H (K.map f.toEmbedding))
local notation "g" => atPointEmbedding M H f a

include hMax in
theorem image_piece_maximal (b : (A).tags) :
    IsMaximalBlock (C).toSimpleGraph (((A).sys.piece b).map g) := by
  apply AdjoinedLeaves.maximal_to_core (C).supp
  have hB : IsMaximalBlock (U).graph ((U).piece ⟨a,b⟩) :=
    InternalSparse.nonseparable_piece_maximal (U) M.receiver_no_cycle _
      (InternalSparse.SplitCompletion.nonseparable_map _ ((A).whole b))
  have hI := hMax ((U).piece ⟨a,b⟩) hB
  have hE : (((A).sys.piece b).map g).map (AdjoinedLeaves.incl (C).supp) =
      ((U).piece ⟨a,b⟩).map f.toEmbedding := by
    change (((A).sys.piece b).map g).map (AdjoinedLeaves.incl (C).supp) =
      (((A).sys.piece b).map J).map f.toEmbedding
    have h₁ := PacketTheorem.map_comp_eq ((A).sys.piece b) g (AdjoinedLeaves.incl (C).supp)
    have h₂ := PacketTheorem.map_comp_eq ((A).sys.piece b) J f.toEmbedding
    exact h₁.trans (show (((A).sys.piece b).map ((J).trans f.toEmbedding)) = _ from h₂.symm)
  exact hE.symm ▸ hI

include hMax in
def atTag (b : (A).tags) : Tag (C).toSimpleGraph :=
  ((maximal_iff_piece (C).toSimpleGraph _).mp (image_piece_maximal M H f a hMax b)).choose

include hMax in
theorem atTag_spec (b : (A).tags) :
    (T).piece (atTag M H f a hMax b) = ((A).sys.piece b).map g :=
  ((maximal_iff_piece (C).toSimpleGraph _).mp (image_piece_maximal M H f a hMax b)).choose_spec.symm

include hMax in
theorem atTag_injective : Function.Injective (atTag M H f a hMax) := by
  intro b d h
  have hh := (atTag_spec M H f a hMax b).symm.trans
    ((congrArg (T).piece h).trans (atTag_spec M H f a hMax d))
  have hEq : (A).sys.piece b = (A).sys.piece d := (SimpleGraph.leftInverse_comap_map g).injective hh
  obtain ⟨x,y,hxy⟩ := ((A).whole b).hasEdge
  have hx := (A).sys.supported hxy
  have hy := (A).sys.supported (hEq ▸ hxy)
  exact InternalSparse.tag_unique (A).sys (A).acyclic hxy.ne hx.1 hx.2 hy.1 hy.2

include hMax in
def hostMap :
    (A).sys.Map T where
  point := g
  tag := ⟨atTag M H f a hMax,atTag_injective M H f a hMax⟩
  mapMem := by
    intro b x h
    have hs : x ∈ ((A).sys.piece b).support := (A).clears b ▸ h
    have he : g x ∈ (((A).sys.piece b).map g).support := by
      rw [SimpleGraph.support_map]
      exact ⟨x,hs,rfl⟩
    change g x ∈ ((T).piece (atTag M H f a hMax b)).support
    exact (atTag_spec M H f a hMax b).symm ▸ he
  mapEdge := by
    intro b x y h
    have he := (map_adj g _ _ _).mpr ⟨x,y,h,rfl,rfl⟩
    exact (atTag_spec M H f a hMax b).symm ▸ he
  reflectEdge := by
    intro b x y _ _ h
    have he : (((A).sys.piece b).map g).Adj (g x) (g y) :=
      atTag_spec M H f a hMax b ▸ h
    obtain ⟨u,v,h,hu,hv⟩ := (map_adj g _ _ _).mp he
    exact ((g).injective hu) ▸ ((g).injective hv) ▸ h

include hMax in
theorem hostMap_onto : OntoMembers (hostMap M H f a hMax) := by
  intro b
  change ((T).piece (atTag M H f a hMax b)).support = _
  rw [atTag_spec M H f a hMax b,SimpleGraph.support_map,← (A).clears b]
  rfl

theorem host_point_degree (hV : PreservesValency (U).graph H f)
    (x : (A).points) (hx : x ≠ (A).parent) :
    valency (T).graph (g x) = (A).wanted x := by
  rw [system_graph]
  have hE := MenuGuestComponents.component_degree H (C) (g x)
  have hO : some x ≠ M.frame.port a := M.owned_of_not_parent a x hx
  let u : M.frame.Owned a := ⟨x,hO⟩
  have he : J x = ⟨a,u⟩ := M.frame.point_owned u
  exact hE.trans ((hV (J x)).symm.trans ((congrArg (valency (U).graph) he).trans (M.receiver_degree a u)))

theorem host_full (_hV : PreservesValency (U).graph H f)
    (hF : ∀ x, valency (U).graph x ≤ m → FillsStar (U).graph H f x)
    (x : (A).points) (hx : x ≠ (A).parent) (h : (A).wanted x ≤ m) :
    FillsStar (A).sys.graph (T).graph g x := by
  have hO : some x ≠ M.frame.port a := M.owned_of_not_parent a x hx
  let u : M.frame.Owned a := ⟨x,hO⟩
  have he : J x = ⟨a,u⟩ := M.frame.point_owned u
  have hV' : valency (U).graph (J x) = (A).wanted x :=
    (congrArg (valency (U).graph) he).trans (M.receiver_degree a u)
  have hStar := M.receiver_full_internal a u h
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    change (T).graph.Adj (g x) (g z)
    rw [system_graph]
    exact (atPointHom M H f a).map_adj hz
  · intro hy
    have hh : H.Adj (f (J x)) y.val := by
      change (T).graph.Adj (g x) y at hy
      rw [system_graph] at hy
      exact hy
    change y.val ∈ H.neighborSet (f (J x)) at hh
    rw [← hF (J x) (hV'.trans_le h)] at hh
    obtain ⟨z,hz,hz'⟩ := hh
    rw [← hStar] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    exact ⟨w,hw,Subtype.ext hz'⟩

#print axioms hostMap_onto
#print axioms host_point_degree
#print axioms host_full
end
end IU.Root.BlockIncidence.OpenReceiver.LocalHostPacket
