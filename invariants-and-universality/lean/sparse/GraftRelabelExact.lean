module
public import PacketGraftExact
public import PacketReadbackExact

@[expose] public section
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.PacketGraft
open CountablePackets
noncomputable section
variable {I : Type u} {X B Y C : I → Type u}

structure Rename (D : Graft I X B) (E : Graft I Y C) where
  point : ∀ i, X i ≃ Y i
  tag : ∀ i, B i ≃ C i
  member : ∀ i t x, x ∈ (D.localSys i).members t ↔
    point i x ∈ (E.localSys i).members (tag i t)
  edge : ∀ i t x y, ((D.localSys i).piece t).Adj x y ↔
    ((E.localSys i).piece (tag i t)).Adj (point i x) (point i y)
  ports : ∀ i, (D.port i).map (point i) = E.port i

namespace Rename
variable {D : Graft I X B} {E : Graft I Y C} (a : Rename D E)

theorem is_port (i : I) (x : X i) : some x = D.port i ↔ some (a.point i x) = E.port i := by
  rw [← a.ports]
  cases hp : D.port i with
  | none => simp
  | some y =>
    exact ⟨congrArg (Option.map (a.point i)),fun h => congrArg some
      ((a.point i).injective (Option.some.inj h))⟩

def owned (i : I) : D.Owned i ≃ E.Owned i :=
  (a.point i).subtypeEquiv (fun x => not_congr (a.is_port i x))

def points : D.Points ≃ E.Points := Equiv.sigmaCongrRight a.owned
def tags : Graft.Tags (B := B) ≃ Graft.Tags (B := C) := Equiv.sigmaCongrRight a.tag

variable (glues : ∀ i, (D.up i).map a.points = E.up i)

include glues in
theorem point_in (i : I) (x : X i) :
    a.points (D.pointIn i x) = E.pointIn i (a.point i x) := by
  by_cases hh : some x = D.port i
  · have he := E.point_external ((a.is_port i x).mp hh)
    have hd := D.point_external hh
    exact Option.some.inj ((congrArg (Option.map a.points) hd.symm).trans ((glues i).trans he))
  · rw [show D.pointIn i x = ⟨i,⟨x,hh⟩⟩ from D.point_owned ⟨x,hh⟩]
    exact (E.point_owned (a.owned i ⟨x,hh⟩)).symm

include glues in
theorem glued_mem (t : Graft.Tags (B := B)) (x : D.Points) :
    x ∈ D.gluedSystem.members t ↔ a.points x ∈ E.gluedSystem.members (a.tags t) := by
  rcases t with ⟨i,t⟩
  constructor
  · rintro ⟨u,hu,he⟩
    refine ⟨a.point i u,(a.member i t u).mp hu,?_⟩
    exact (a.point_in glues i u).symm.trans (congrArg a.points he)
  · rintro ⟨u,hu,he⟩
    obtain ⟨v,rfl⟩ := (a.point i).surjective u
    exact ⟨v,(a.member i t v).mpr hu,a.points.injective ((a.point_in glues i v).trans he)⟩

include glues in
theorem glued_edge (t : Graft.Tags (B := B)) (x y : D.Points) :
    (D.gluedSystem.piece t).Adj x y ↔
      (E.gluedSystem.piece (a.tags t)).Adj (a.points x) (a.points y) := by
  rcases t with ⟨i,t⟩
  constructor
  · intro h
    obtain ⟨u,v,hu,he,hf⟩ := (SimpleGraph.map_adj (D.pointIn i) _ _ _).mp h
    exact (SimpleGraph.map_adj (E.pointIn i) _ _ _).mpr
      ⟨a.point i u,a.point i v,(a.edge i t u v).mp hu,
       (a.point_in glues _ _).symm.trans (congrArg a.points he),
       (a.point_in glues _ _).symm.trans (congrArg a.points hf)⟩
  · intro h
    obtain ⟨u,v,hu,he,hf⟩ := (SimpleGraph.map_adj (E.pointIn i) _ _ _).mp h
    obtain ⟨u,rfl⟩ := (a.point i).surjective u
    obtain ⟨v,rfl⟩ := (a.point i).surjective v
    exact (SimpleGraph.map_adj (D.pointIn i) _ _ _).mpr ⟨u,v,(a.edge i t u v).mpr hu,
      a.points.injective ((a.point_in glues _ _).trans he),
      a.points.injective ((a.point_in glues _ _).trans hf)⟩

include glues in
def systemMap : D.gluedSystem.Map E.gluedSystem where
  point := a.points.toEmbedding
  tag := a.tags.toEmbedding
  mapMem := fun {t x} h => (a.glued_mem glues t x).mp h
  mapEdge := fun {t x y} h => (a.glued_edge glues t x y).mp h
  reflectEdge := fun {t x y} _ _ h => (a.glued_edge glues t x y).mpr h

include glues in
theorem onto : OntoMembers (a.systemMap glues) := by
  intro t
  ext x
  obtain ⟨u,rfl⟩ := a.points.surjective x
  change a.points u ∈ E.gluedSystem.members (a.tags t) ↔ a.points u ∈ a.points '' D.gluedSystem.members t
  exact (a.glued_mem glues t u).symm.trans
    ⟨fun h => ⟨u,h,rfl⟩,fun ⟨z,hz,h⟩ => (a.points.injective h) ▸ hz⟩

include glues in
def graphIso : D.gluedSystem.graph ≃g E.gluedSystem.graph where
  toEquiv := a.points
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      obtain ⟨t,ht⟩ := iSup_adj.mp h
      obtain ⟨z,rfl⟩ := a.tags.surjective t
      exact iSup_adj.mpr ⟨z,(a.glued_edge glues z x y).mpr ht⟩
    · intro h
      obtain ⟨t,ht⟩ := iSup_adj.mp h
      exact iSup_adj.mpr ⟨a.tags t,(a.glued_edge glues t x y).mp ht⟩

#print axioms graphIso
#print axioms onto
end Rename
end
end IU.Root.BlockIncidence.PacketGraft
