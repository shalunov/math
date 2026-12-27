import PermJoinReduction
open Lean Elab Command
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 12000
run_cmd do
  let env ← getEnv
  let data := env.header.moduleData
  let mods := env.header.moduleNames
  let mut total := 0
  for h : i in *...data.size do
    let m := mods[i]!
    if m.toString.startsWith "PermJoin" then
      for decl in data[i].constants do
        let axs ← Lean.collectAxioms decl.name
        let bad := axs.filter fun a => !([`Classical.choice, `propext, `Quot.sound ].contains a)
        if !bad.isEmpty then
          throwError "nonstandard axioms on {decl.name} {bad}"
        if decl.isUnsafe then
          throwError "unsafe declaration {decl.name}"
        IO.println s!"TRANSITIVE\t{m}\t{decl.name}\t{axs}"
        total := total + 1
  IO.println s!"TOTAL\t{total}"
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.proofs false
set_option format.width 140

#print axioms IU874.PermJoin.CodesRed
#print IU874.PermJoin.CodesRed
#print axioms IU874.PermJoin.Upper
#print IU874.PermJoin.Upper
#print axioms IU874.PermJoin.Least
#print IU874.PermJoin.Least
#print axioms IU874.PermJoin.Block
#print IU874.PermJoin.Block
#print axioms IU874.PermJoin.Test
#print IU874.PermJoin.Test
#print axioms IU874.PermJoin.MinTest
#print IU874.PermJoin.MinTest
#print axioms IU874.PermJoin.Cell
#print IU874.PermJoin.Cell
#print axioms IU874.PermJoin.dTest
#check @IU874.PermJoin.dTest
#print axioms IU874.PermJoin.dMin
#check @IU874.PermJoin.dMin
#print axioms IU874.PermJoin.dCell
#check @IU874.PermJoin.dCell
#print axioms IU874.PermJoin.test_iff
#check @IU874.PermJoin.test_iff
#print axioms IU874.PermJoin.min_iff
#check @IU874.PermJoin.min_iff
#print axioms IU874.PermJoin.cell_iff
#check @IU874.PermJoin.cell_iff
#print axioms IU874.PermJoin.block_set
#check @IU874.PermJoin.block_set
#print axioms IU874.PermJoin.diagram_of_mode
#check @IU874.PermJoin.diagram_of_mode
#print axioms IU874.PermJoin.ordered_image
#check @IU874.PermJoin.ordered_image
#print axioms IU874.PermJoin.internal_splicer
#check @IU874.PermJoin.internal_splicer
#print axioms IU874.PermJoin.Descends
#print IU874.PermJoin.Descends
#print axioms IU874.PermJoin.descent
#check @IU874.PermJoin.descent
#print axioms IU874.PermJoin.Diagram
#print IU874.PermJoin.Diagram
#print axioms IU874.PermJoin.fiber_move
#check @IU874.PermJoin.fiber_move
#print axioms IU874.PermJoin.upper_move
#check @IU874.PermJoin.upper_move
#print axioms IU874.PermJoin.block_move
#check @IU874.PermJoin.block_move
#print axioms IU874.PermJoin.marked_array
#check @IU874.PermJoin.marked_array
#print axioms IU874.PermJoin.Fiber
#print IU874.PermJoin.Fiber
#print axioms IU874.PermJoin.Slice
#print IU874.PermJoin.Slice
#print axioms IU874.PermJoin.Pack
#print IU874.PermJoin.Pack
#print axioms IU874.PermJoin.Independent
#print IU874.PermJoin.Independent
#print axioms IU874.PermJoin.dSlice
#check @IU874.PermJoin.dSlice
#print axioms IU874.PermJoin.dPack
#check @IU874.PermJoin.dPack
#print axioms IU874.PermJoin.fiber_exists
#check @IU874.PermJoin.fiber_exists
#print axioms IU874.PermJoin.fiber_partition
#check @IU874.PermJoin.fiber_partition
#print axioms IU874.PermJoin.slice_exists
#check @IU874.PermJoin.slice_exists
#print axioms IU874.PermJoin.slice_read
#check @IU874.PermJoin.slice_read
#print axioms IU874.PermJoin.packed
#check @IU874.PermJoin.packed
#print axioms IU874.PermJoin.pack_read
#check @IU874.PermJoin.pack_read
#print axioms IU874.PermJoin.MachineLaws
#print IU874.PermJoin.MachineLaws
#print axioms IU874.PermJoin.transfer_upper
#check @IU874.PermJoin.transfer_upper
#print axioms IU874.PermJoin.block_degree
#check @IU874.PermJoin.block_degree
#print axioms IU874.PermJoin.finite_least
#check @IU874.PermJoin.finite_least
#print axioms IU874.PermJoin.atD
#check @IU874.PermJoin.atD
#print axioms IU874.PermJoin.unique_graph
#check @IU874.PermJoin.unique_graph
#print axioms IU874.PermJoin.internal_induction
#check @IU874.PermJoin.internal_induction
#print axioms IU874.PermJoin.member_of_uf
#check @IU874.PermJoin.member_of_uf
#print axioms IU874.PermJoin.joined_image
#check @IU874.PermJoin.joined_image
#print axioms IU874.PermJoin.uf_equal
#check @IU874.PermJoin.uf_equal
#print axioms IU874.PermJoin.unpacked
#check @IU874.PermJoin.unpacked
#print axioms IU874.PermJoin.block_bijection
#check @IU874.PermJoin.block_bijection
#print axioms IU874.PermJoin.event_size
#check @IU874.PermJoin.event_size
#print axioms IU874.PermJoin.Draw
#print IU874.PermJoin.Draw
#print axioms IU874.PermJoin.Fresh
#print IU874.PermJoin.Fresh
#print axioms IU874.PermJoin.Iterated
#print IU874.PermJoin.Iterated
#print axioms IU874.PermJoin.row_integral
#check @IU874.PermJoin.row_integral
#print axioms IU874.PermJoin.iterated_integral
#check @IU874.PermJoin.iterated_integral
#print axioms IU874.PermJoin.Seen
#print IU874.PermJoin.Seen
#print axioms IU874.PermJoin.dSeen
#check @IU874.PermJoin.dSeen
#print axioms IU874.PermJoin.seen_iff
#check @IU874.PermJoin.seen_iff
#print axioms IU874.PermJoin.extract
#check @IU874.PermJoin.extract
#print axioms IU874.PermJoin.read_parameter
#check @IU874.PermJoin.read_parameter
#print axioms IU874.PermJoin.Together
#print IU874.PermJoin.Together
#print axioms IU874.PermJoin.Splice
#print IU874.PermJoin.Splice
#print axioms IU874.PermJoin.Record
#print IU874.PermJoin.Record
#print axioms IU874.PermJoin.dSplice
#check @IU874.PermJoin.dSplice
#print axioms IU874.PermJoin.dRecord
#check @IU874.PermJoin.dRecord
#print axioms IU874.PermJoin.record_pair
#check @IU874.PermJoin.record_pair
#print axioms IU874.PermJoin.splice_iff
#check @IU874.PermJoin.splice_iff
#print axioms IU874.PermJoin.assemble
#check @IU874.PermJoin.assemble
#print axioms IU874.PermJoin.readback
#check @IU874.PermJoin.readback
#print axioms IU874.PermJoin.Mode
#print IU874.PermJoin.Mode
#print axioms IU874.PermJoin.ModeCode
#print IU874.PermJoin.ModeCode
#print axioms IU874.PermJoin.dMode
#check @IU874.PermJoin.dMode
#print axioms IU874.PermJoin.mode_iff
#check @IU874.PermJoin.mode_iff
#print axioms IU874.PermJoin.mode_graph
#check @IU874.PermJoin.mode_graph
#print axioms IU874.PermJoin.modal_event
#check @IU874.PermJoin.modal_event
#print axioms IU874.PermJoin.Normal
#print IU874.PermJoin.Normal
#print axioms IU874.PermJoin.Chart
#print IU874.PermJoin.Chart
#print axioms IU874.PermJoin.dChart
#check @IU874.PermJoin.dChart
#print axioms IU874.PermJoin.chart_iff
#check @IU874.PermJoin.chart_iff
#print axioms IU874.PermJoin.normal_unique
#check @IU874.PermJoin.normal_unique
#print axioms IU874.PermJoin.normal_compare
#check @IU874.PermJoin.normal_compare
#print axioms IU874.PermJoin.orbit_tuple
#check @IU874.PermJoin.orbit_tuple
#print axioms IU874.PermJoin.has_rep
#check @IU874.PermJoin.has_rep
#print axioms IU874.PermJoin.centered
#check @IU874.PermJoin.centered
#print axioms IU874.PermJoin.same_class
#check @IU874.PermJoin.same_class
#print axioms IU874.PermJoin.normalized_fix
#check @IU874.PermJoin.normalized_fix
#print axioms IU874.PermJoin.restrict_fix
#check @IU874.PermJoin.restrict_fix
#print axioms IU874.PermJoin.normalized_residual
#check @IU874.PermJoin.normalized_residual
#print axioms IU874.PermJoin.simultaneous
#check @IU874.PermJoin.simultaneous
#print axioms IU874.PermJoin.Ordered
#print IU874.PermJoin.Ordered
#print axioms IU874.PermJoin.ordered_law
#check @IU874.PermJoin.ordered_law
#print axioms IU874.PermJoin.ordered_projection
#check @IU874.PermJoin.ordered_projection
#print axioms IU874.PermJoin.ordered_shift
#check @IU874.PermJoin.ordered_shift
#print axioms IU874.PermJoin.pair_transport
#check @IU874.PermJoin.pair_transport
#print axioms IU874.PermJoin.tensor_read
#check @IU874.PermJoin.tensor_read
#print axioms IU874.PermJoin.outer_transport
#check @IU874.PermJoin.outer_transport
#print axioms IU874.PermJoin.Reindex
#print IU874.PermJoin.Reindex
#print axioms IU874.PermJoin.row_shift
#check @IU874.PermJoin.row_shift
#print axioms IU874.PermJoin.shift_open
#check @IU874.PermJoin.shift_open
#print axioms IU874.PermJoin.shift_contains
#check @IU874.PermJoin.shift_contains
#print axioms IU874.PermJoin.lift_bound
#check @IU874.PermJoin.lift_bound
#print axioms IU874.PermJoin.Copies
#print IU874.PermJoin.Copies
#print axioms IU874.PermJoin.dCopies
#check @IU874.PermJoin.dCopies
#print axioms IU874.PermJoin.copies_iff
#check @IU874.PermJoin.copies_iff
#print axioms IU874.PermJoin.glue
#check @IU874.PermJoin.glue
#print axioms IU874.PermJoin.glue_tuple
#check @IU874.PermJoin.glue_tuple
#print axioms IU874.PermJoin.glue_unique
#check @IU874.PermJoin.glue_unique
#print axioms IU874.PermJoin.AllPlacements
#print IU874.PermJoin.AllPlacements
#print axioms IU874.PermJoin.dPlacements
#check @IU874.PermJoin.dPlacements
#print axioms IU874.PermJoin.placement_set
#check @IU874.PermJoin.placement_set
#print axioms IU874.PermJoin.residual_obstruction
#check @IU874.PermJoin.residual_obstruction
#print axioms IU874.PermJoin.Splits
#print IU874.PermJoin.Splits
#print axioms IU874.PermJoin.product_chart
#check @IU874.PermJoin.product_chart
#print axioms IU874.PermJoin.product_counts
#check @IU874.PermJoin.product_counts
#print axioms IU874.PermJoin.Project
#print IU874.PermJoin.Project
#print axioms IU874.PermJoin.dProject
#check @IU874.PermJoin.dProject
#print axioms IU874.PermJoin.default_graph
#check @IU874.PermJoin.default_graph
#print axioms IU874.PermJoin.projection_exists
#check @IU874.PermJoin.projection_exists
#print axioms IU874.PermJoin.residual_projection
#check @IU874.PermJoin.residual_projection
#print axioms IU874.PermJoin.ordered_product
#check @IU874.PermJoin.ordered_product
#print axioms IU874.PermJoin.fresh_obstruction
#check @IU874.PermJoin.fresh_obstruction
#print axioms IU874.PermJoin.no_failed_sections
#check @IU874.PermJoin.no_failed_sections
#print axioms IU874.PermJoin.quotient_sections
#check @IU874.PermJoin.quotient_sections
#print axioms IU874.PermJoin.shift_budget
#check @IU874.PermJoin.shift_budget
#print axioms IU874.PermJoin.reindex_ae
#check @IU874.PermJoin.reindex_ae
#print axioms IU874.PermJoin.shift_draw
#check @IU874.PermJoin.shift_draw
