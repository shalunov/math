import IU1077RawTree
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Sewing.Raw.At
#print IU1077.Cap.Development.Incidence.Sewing.Raw.Fresh
#print IU1077.Cap.Development.Incidence.Sewing.Raw.Position
#print IU1077.Cap.Development.Incidence.Sewing.Raw.pos
#print IU1077.Cap.Development.Incidence.Sewing.Raw.Join
#print IU1077.Cap.Development.Incidence.Sewing.Raw.Vertex
#print IU1077.Cap.Development.Incidence.Sewing.Raw.corner
#print IU1077.Cap.Development.Incidence.Sewing.Raw.Edge
#print IU1077.Cap.Development.Incidence.Sewing.Raw.seam
#print IU1077.Cap.Development.Incidence.Sewing.Raw.Link
#print IU1077.Cap.Development.Incidence.Sewing.Raw.pop
#print IU1077.Cap.Development.Incidence.Sewing.Raw.push
#print IU1077.Cap.Development.Incidence.Sewing.Raw.prune
#print IU1077.Cap.Development.Incidence.Sewing.Raw.graftEquiv
#print IU1077.Cap.Development.Incidence.Sewing.Raw.Route
#print IU1077.Cap.Development.Incidence.Sewing.Raw.Connected
#print IU1077.Cap.Development.Incidence.Sewing.Raw.Acyclic
#print IU1077.Cap.Development.Incidence.Sewing.Raw.Tree
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.At.lt
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.At.lt
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.At.mem
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.At.mem
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.At.unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.At.unique
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.split_at
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.split_at
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.first
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.first
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.second
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.second
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.retained
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.retained
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.far_pair
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.far_pair
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.erase_lt
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.erase_lt
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.no_alternation
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.no_alternation
#check @IU1077.Cap.Development.Incidence.Sewing.Stitched.noncrossing
#print axioms IU1077.Cap.Development.Incidence.Sewing.Stitched.noncrossing
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.ports_noncrossing
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.ports_noncrossing
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.pos_val
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.pos_val
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.pos_zero
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.pos_zero
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.pos_end
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.pos_end
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.pos_le
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.pos_le
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.cyclic_eval
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.cyclic_eval
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.wrap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.wrap
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.joined
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.joined
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.joined_rev
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.joined_rev
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.represent
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.represent
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.finite_vertices
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.finite_vertices
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.empty_root
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.empty_root
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.descend_corner
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.descend_corner
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.supported
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.supported
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.seam_surjective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.seam_surjective
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.finite_edges
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.finite_edges
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.seam_eq
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.seam_eq
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.opposite_exists
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.opposite_exists
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.reverse_link
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.reverse_link
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.same_seam
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.same_seam
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.split_corner
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.split_corner
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.push_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.push_start
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.push_end
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.push_end
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.push_ok
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.push_ok
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.pop_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.pop_start
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.pop_end
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.pop_end
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.pop_ok
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.pop_ok
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.insert_corner
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.insert_corner
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.remove_corner
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.remove_corner
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.insert_split
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.insert_split
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.remove_leaf
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.remove_leaf
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.remove_insert
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.remove_insert
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.rebuild_remove
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.rebuild_remove
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.insert_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.insert_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.leaf_new
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.leaf_new
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.leaf_or_old
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.leaf_or_old
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.corner_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.corner_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.middle_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.middle_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.remaining_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.remaining_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.append_split
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.append_split
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.retained_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.retained_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.link_insert
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.link_insert
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.fresh_absent
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.fresh_absent
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.outward
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.outward
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.inward
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.inward
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.links
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.links
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.old_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.old_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.leaf_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.leaf_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.keys_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.keys_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.key_lt
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.key_lt
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.graft_bijective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.graft_bijective
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.graft_key
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.graft_key
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.old_readback
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.old_readback
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.new_readback
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.new_readback
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.no_edges
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.no_edges
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.two_occurrences
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.two_occurrences
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.Route.append
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.Route.append
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.Route.reverse
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.Route.reverse
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.Route.inserted
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.Route.inserted
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.connected_step
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.connected_step
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.avoid
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.avoid
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.avoid_side
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.avoid_side
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.crosses
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.crosses
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.acyclic_step
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.acyclic_step
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.next_pos
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.next_pos
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.address
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.address
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.address_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.address_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.all_corners
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.all_corners
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.follow
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.follow
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.circuit
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.circuit
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.empty_connected
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.empty_connected
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.empty_acyclic
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.empty_acyclic
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.tree_induction
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.tree_induction
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.no_loop
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.no_loop
#check @IU1077.Cap.Development.Incidence.Sewing.Raw.no_parallel
#print axioms IU1077.Cap.Development.Incidence.Sewing.Raw.no_parallel
#check @IU1077.Cap.Development.Incidence.Sewing.Stitched.raw_tree
#print axioms IU1077.Cap.Development.Incidence.Sewing.Stitched.raw_tree
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.ports_tree
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.ports_tree
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_contour
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_contour
#check @IU1077.Cap.Development.Incidence.Sewing.upstairs_raw_contour
#print axioms IU1077.Cap.Development.Incidence.Sewing.upstairs_raw_contour

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077RawNoncrossing, `IU1077RawCorners, `IU1077RawInsertion, `IU1077RawDeletion, `IU1077RawSeams, `IU1077RawEdges, `IU1077RawRoutes, `IU1077RawContour, `IU1077RawTree]
  let selected : NameSet := modules.foldl (fun s n => s.insert n) {}
  let mut visited : NameSet := {}
  let mut count : Nat := 0
  for (n,_) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !selected.contains owner then continue
    visited := visited.insert owner
    let some info := env.find? n | throwError "missing declaration {n}"
    if info.type.hasFVar || info.type.hasLooseBVars || info.type.hasMVar then
      throwError "open type on {n}"
    if let some v := info.value? then
      if v.hasFVar || v.hasLooseBVars || v.hasMVar then
        throwError "open value on {n}"
    if info.isUnsafe then throwError "unsafe declaration {n}"
    if let .axiomInfo _ := info then throwError "axiom declaration {n}"
    IO.println s!"CLOSED {owner} {n}"
    let ax ← collectAxioms n
    for a in ax do
      unless allowed.contains a do throwError "unexpected axiom {a} on {n}"
    IO.println s!"AXIOMS {owner} {n} {ax}"
    count := count + 1
  for owner in modules do
    unless visited.contains owner do throwError "missing module {owner}"
  logInfo m!"Standard axiom audit passed on {count} declarations across {modules.size} modules."
