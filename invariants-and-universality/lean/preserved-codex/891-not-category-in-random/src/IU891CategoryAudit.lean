import IU891NotCategoryInRandom

/-! Named signatures and transitive axiom reports for the scoped exclusion. -/
set_option autoImplicit false
set_option pp.proofs false

#check @IU891.Simulation.entry
#print axioms IU891.Simulation.entry
#check @IU891.Simulation.stored
#print axioms IU891.Simulation.stored
#check @IU891.Simulation.stored_inside
#print axioms IU891.Simulation.stored_inside
#check @IU891.Simulation.stack_bound
#print axioms IU891.Simulation.stack_bound
#check @IU891.Simulation.binary
#print axioms IU891.Simulation.binary
#check @IU891.Simulation.width
#print axioms IU891.Simulation.width
#check @IU891.Simulation.stored_eq
#print axioms IU891.Simulation.stored_eq
#check @IU891.Simulation.fetch_spec
#print axioms IU891.Simulation.fetch_spec
#check @IU891.Simulation.eqIf
#print axioms IU891.Simulation.eqIf
#check @IU891.Simulation.initial
#print axioms IU891.Simulation.initial
#check @IU891.Simulation.writeReg
#print axioms IU891.Simulation.writeReg
#check @IU891.Simulation.initial_comp
#print axioms IU891.Simulation.initial_comp
#check @IU891.Simulation.write_comp
#print axioms IU891.Simulation.write_comp
#check @IU891.Simulation.tag
#print axioms IU891.Simulation.tag
#check @IU891.Simulation.halt
#print axioms IU891.Simulation.halt
#check @IU891.Simulation.advance
#print axioms IU891.Simulation.advance
#check @IU891.Simulation.tag_comp
#print axioms IU891.Simulation.tag_comp
#check @IU891.Simulation.halt_comp
#print axioms IU891.Simulation.halt_comp
#check @IU891.Simulation.advance_comp
#print axioms IU891.Simulation.advance_comp
#check @IU891.Simulation.run
#print axioms IU891.Simulation.run
#check @IU891.Simulation.run_comp
#print axioms IU891.Simulation.run_comp
#check @IU891.Simulation.step_def
#print axioms IU891.Simulation.step_def
#check @IU891.Simulation.run_zero
#print axioms IU891.Simulation.run_zero
#check @IU891.Simulation.run_succ
#print axioms IU891.Simulation.run_succ
#check @IU891.Simulation.Tracks
#print axioms IU891.Simulation.Tracks
#check @IU891.Simulation.tracks_initial
#print axioms IU891.Simulation.tracks_initial
#check @IU891.Simulation.Tracks.write
#print axioms IU891.Simulation.Tracks.write
#check @IU891.Simulation.Tracks.keep
#print axioms IU891.Simulation.Tracks.keep
#check @IU891.Simulation.dec_iff
#print axioms IU891.Simulation.dec_iff
#check @IU891.Simulation.succ_injective
#print axioms IU891.Simulation.succ_injective
#check @IU891.Simulation.one_succ
#print axioms IU891.Simulation.one_succ
#check @IU891.Simulation.advance_spec
#print axioms IU891.Simulation.advance_spec
#check @IU891.Simulation.AtTime
#print axioms IU891.Simulation.AtTime
#check @IU891.Simulation.run_inside
#print axioms IU891.Simulation.run_inside
#check @IU891.Simulation.time_def
#print axioms IU891.Simulation.time_def
#check @IU891.Simulation.Transitions
#print axioms IU891.Simulation.Transitions
#check @IU891.Simulation.time_step
#print axioms IU891.Simulation.time_step
#check @IU891.Simulation.first
#print axioms IU891.Simulation.first
#check @IU891.Simulation.trace_sim
#print axioms IU891.Simulation.trace_sim
#check @IU891.Simulation.stopTime
#print axioms IU891.Simulation.stopTime
#check @IU891.Simulation.first_time
#print axioms IU891.Simulation.first_time
#check @IU891.Simulation.computes_to_TLe
#print axioms IU891.Simulation.computes_to_TLe
#check @IU891.CategoryBridge.bit_iff
#print axioms IU891.CategoryBridge.bit_iff
#check @IU891.CategoryBridge.tail_iff
#print axioms IU891.CategoryBridge.tail_iff
#check @IU891.CategoryBridge.class_iff
#print axioms IU891.CategoryBridge.class_iff
#check @IU891.CategoryBridge.target_iff
#print axioms IU891.CategoryBridge.target_iff
#check @IU891.CategoryBridge.double_eq
#print axioms IU891.CategoryBridge.double_eq
#check @IU891.CategoryBridge.interleave_eq
#print axioms IU891.CategoryBridge.interleave_eq
#check @IU891.CategoryBridge.maps_edge
#print axioms IU891.CategoryBridge.maps_edge
#check @IU891.CategoryBridge.physical_list
#print axioms IU891.CategoryBridge.physical_list
#check @IU891.CategoryBridge.tuple_domain
#print axioms IU891.CategoryBridge.tuple_domain
#check @IU891.CategoryBridge.memberClass
#print axioms IU891.CategoryBridge.memberClass
#check @IU891.CategoryBridge.imageClass
#print axioms IU891.CategoryBridge.imageClass
#check @IU891.CategoryBridge.imageClassV
#print axioms IU891.CategoryBridge.imageClassV
#check @IU891.CategoryBridge.imageClass_eq
#print axioms IU891.CategoryBridge.imageClass_eq
#check @IU891.CategoryBridge.imageClass_mem
#print axioms IU891.CategoryBridge.imageClass_mem
#check @IU891.CategoryBridge.tuple_read
#print axioms IU891.CategoryBridge.tuple_read
#check @IU891.CategoryBridge.imageTuple
#print axioms IU891.CategoryBridge.imageTuple
#check @IU891.CategoryBridge.imageTupleV
#print axioms IU891.CategoryBridge.imageTupleV
#check @IU891.CategoryBridge.imageTuple_maps
#print axioms IU891.CategoryBridge.imageTuple_maps
#check @IU891.CategoryBridge.imageTuple_mem
#print axioms IU891.CategoryBridge.imageTuple_mem
#check @IU891.CategoryBridge.imageTuple_get
#print axioms IU891.CategoryBridge.imageTuple_get
#check @IU891.CategoryBridge.sample_eq
#print axioms IU891.CategoryBridge.sample_eq
#check @IU891.CategoryBridge.sectionGraph
#print axioms IU891.CategoryBridge.sectionGraph
#check @IU891.CategoryBridge.section_mem
#print axioms IU891.CategoryBridge.section_mem
#check @IU891.CategoryBridge.section_edge
#print axioms IU891.CategoryBridge.section_edge
#check @IU891.CategoryBridge.arbitrary_map
#print axioms IU891.CategoryBridge.arbitrary_map
#check @IU891.CategoryBridge.value_eq
#print axioms IU891.CategoryBridge.value_eq
#check @IU891.CategoryBridge.section_constant
#print axioms IU891.CategoryBridge.section_constant
#check @IU891.Ordered.not_CategoryInRandom
#print axioms IU891.Ordered.not_CategoryInRandom

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Ordered.not_CategoryInRandom
