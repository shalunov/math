module
public import MenuCutExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.MenuCut.AnchoredOrientation
open PacketCut PacketJoin CountablePackets Unfold
noncomputable section
variable {V B W J : Type u} {S : System V B} {T : System W J}
variable (e : S.Map T) (r : V) (r' : W)
variable (hS : S.incidence.Preconnected) (hT : T.incidence.Preconnected) (hF : CycleFree T.incidence)
variable (tail : T.incidence.Walk (e.incidenceHom (.inl r)) (.inl r')) (hPath : tail.IsPath)
variable (hNew : ∀ z, e.incidenceHom z ∉ tail.support.tail)

include hF hPath hNew in
theorem rooted_rank_offset (x : V ⊕ B) :
    (FullOrientation T r' hT).rank (e.incidenceHom x) =
      (FullOrientation S r hS).rank x + tail.length := by
  let p := (choosePath hS x (.inl r)).val.map e.incidenceHom
  have hp : p.IsPath := (choosePath hS x (.inl r)).property.map e.incidenceHom_injective
  have hP : (p.append tail).IsPath := by
    rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
    refine ⟨hp.support_nodup,hPath.support_nodup.tail,?_⟩
    intro a ha hb
    have hEq := (choosePath hS x (.inl r)).val.support_map e.incidenceHom
    change a ∈ ((choosePath hS x (.inl r)).val.map e.incidenceHom).support at ha
    rw [hEq] at ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    exact hNew z hb
  have he := hF.unique_walk_path (choosePath hT (e.incidenceHom x) (.inl r')).val
    (p.append tail) (choosePath hT (e.incidenceHom x) (.inl r')).property hP
  rw [root_rank_path_length,root_rank_path_length,he,Walk.length_append]
  exact congrArg (fun l => l + tail.length) (Walk.length_map _ _)

include hF hPath hNew in
theorem rooted_edge_offset {x y : V ⊕ B} (h : (FullOrientation S r hS).R x y) :
    (FullOrientation T r' hT).R (e.incidenceHom x) (e.incidenceHom y) := by
  rcases full_root_edge_direction T.incidence (.inl r') hT hF
    (e.incidenceHom.map_adj (actual_wrapper_adj _ _ _ h)) with h'|h'
  · exact h'
  · have h1 := (FullOrientation T r' hT).raises h'
    rw [rooted_rank_offset e r r' hS hT hF tail hPath hNew,
      rooted_rank_offset e r r' hS hT hF tail hPath hNew] at h1
    have h2 := (FullOrientation S r hS).raises h
    omega

#print axioms rooted_rank_offset
#print axioms rooted_edge_offset
end
end IU.Root.BlockIncidence.MenuCut.AnchoredOrientation
