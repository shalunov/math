module
public import CompletedPacketRecutExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar
open OrdinaryBlocks CountablePackets PacketGraft OpenMenu MenuNormalization
noncomputable section
variable {V B W J : Type u} {S : System V B} {T : System W J} (f : S.graph ↪g T.graph)
variable (hS : CycleFree S.incidence) (nS : ∀ t, Nonseparable (S.piece t))
variable (clearS : ∀ t, S.members t = (S.piece t).support)
variable (clearT : ∀ t, T.members t = (T.piece t).support)
variable (pieces : ∀ t, ∃ a, T.piece a = (S.piece t).map f.toEmbedding)

include hS nS in
theorem exactPieceTag_inj :
    Function.Injective (fun t => (pieces t).choose) := by
  intro t a he
  have hp := (pieces t).choose_spec.symm.trans ((congrArg T.piece he).trans (pieces a).choose_spec)
  have hK : S.piece t = S.piece a := (SimpleGraph.leftInverse_comap_map f.toEmbedding).injective hp
  obtain ⟨x,y,hxy⟩ := (nS t).hasEdge
  have hY := hK ▸ hxy
  exact InternalSparse.tag_unique S hS hxy.ne
    (S.supported hxy).1 (S.supported hxy).2 (S.supported hY).1 (S.supported hY).2

include hS nS in
def exactPieceMap : S.Map T where
  point := f.toEmbedding
  tag := ⟨fun t => (pieces t).choose, exactPieceTag_inj f hS nS pieces⟩
  mapMem := by
    intro t x hx
    change f x ∈ T.members ((pieces t).choose)
    rw [clearT,(pieces t).choose_spec,SimpleGraph.support_map,← clearS]
    exact ⟨x,hx,rfl⟩
  mapEdge := by
    intro t x y h
    change (T.piece ((pieces t).choose)).Adj (f x) (f y)
    rw [(pieces t).choose_spec]
    exact (map_adj f.toEmbedding _ _ _).mpr ⟨x,y,h,rfl,rfl⟩
  reflectEdge := by
    intro t x y _ _ h
    change (T.piece ((pieces t).choose)).Adj (f x) (f y) at h
    rw [(pieces t).choose_spec] at h
    obtain ⟨z,w,h,hz,hw⟩ := (map_adj f.toEmbedding _ _ _).mp h
    exact f.injective hz ▸ f.injective hw ▸ h

include hS nS in
theorem exactPieceMap_onto : OntoMembers (exactPieceMap f hS nS clearS clearT pieces) := by
  intro t
  change T.members ((pieces t).choose) = f '' S.members t
  rw [clearT,(pieces t).choose_spec,SimpleGraph.support_map,← clearS]
  rfl

end
end IU.Root.BlockIncidence.WholeStar
