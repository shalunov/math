module
public import PacketSystemComponentExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.SystemComponent
open OpenMenu PacketCut PacketJoin MenuNormalization CountablePackets MenuCut OrdinaryBlocks
noncomputable section
variable {V B W J : Type u} {S : System V B} {T : System W J}
variable (e : S.Map T) (ho : OntoMembers e) (r : V) (hS : S.graph.Preconnected)
local notation "C₀" => system T (e.point r)

def insidePoint (x : V) : Inside T (e.point r) :=
  ⟨e.point x,ConnectedComponent.eq.mpr ((hS x r).map e.graphHom)⟩

def insideTag (t : B) : LocalTag T (e.point r) :=
  ⟨e.tag t,by
    intro y hy
    rw [ho t] at hy
    obtain ⟨z,_,rfl⟩ := hy
    exact (insidePoint e r hS z).property⟩

def componentMap : S.Map (C₀) where
  point := ⟨insidePoint e r hS,fun _ _ h => e.point.injective (congrArg Subtype.val h)⟩
  tag := ⟨insideTag e ho r hS,fun _ _ h => e.tag.injective (congrArg Subtype.val h)⟩
  mapMem := fun h => e.mapMem h
  mapEdge := fun h => e.mapEdge h
  reflectEdge := fun hx hy h => e.reflectEdge hx hy h

theorem componentMap_onto : OntoMembers (componentMap e ho r hS) := by
  intro t
  ext y
  constructor
  · intro h
    have he : y.val ∈ T.members (e.tag t) := h
    rw [ho t] at he
    obtain ⟨x,hx,hx'⟩ := he
    exact ⟨x,hx,Subtype.ext hx'⟩
  · rintro ⟨x,hx,rfl⟩
    exact e.mapMem hx

variable (nT : ∀ t, Nonseparable (T.piece t)) (cT : ∀ t, T.members t = (T.piece t).support)

include nT cT in
theorem componentMap_same_degree (x : V) :
    valency (C₀).graph ((componentMap e ho r hS).point x) = valency T.graph (e.point x) :=
  degree T (e.point r) nT cT _

include nT cT in
theorem componentMap_full (x : V) (h : FillsStar S.graph T.graph e.point x) :
    FillsStar S.graph (C₀).graph (componentMap e ho r hS).point x := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (componentMap e ho r hS).graphHom.map_adj hz
  · intro hy
    have h' : T.graph.Adj (e.point x) y.val := by
      rw [show (C₀).graph = (T.graph.connectedComponentMk (e.point r)).toSimpleGraph from
          graph_eq T (e.point r) nT cT] at hy
      exact hy
    obtain ⟨z,hz,hz'⟩ := h.symm ▸ (show y.val ∈ T.graph.neighborSet (e.point x) from h')
    exact ⟨z,hz,Subtype.ext hz'⟩

#print axioms componentMap_onto
#print axioms componentMap_full
end
end IU.Root.BlockIncidence.WholeStar.SystemComponent
