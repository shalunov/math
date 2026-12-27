import IU881OneInput
open IU823FO IU881 IU881.Shift
universe u

#check (IU881.Printed : Model.{u} → Prop)
#check (IU881.Shift.shifted_law :
  ∀ {M : Model.{u}} {I J a b σ : M.obj}, lists M I a → lists M J b →
    Maps M J I σ →
    (∀ j k, M.mem j J → M.mem k J → read M σ j = read M σ k → j = k) →
    (∀ j, M.mem j J → TLe (view M (read M a (read M σ j))) (view M (read M b j))) →
    let F := shiftGraph M I J b σ
    Maps M (vectors M I) (vectors M J) F ∧
    (∀ B, M.sub B (vectors M J) →
      (M.mem B (coins M J b) ↔ M.mem (pull M (vectors M I) F B) (coins M I a))) ∧
    Maps M (source M I) (source M J) (keepFirst M I F) ∧
    ∀ B, M.sub B (source M J) →
      (M.mem B (outer M J b) ↔
       M.mem (pull M (source M I) (keepFirst M I F) B) (outer M I a)))
#check (IU881.Shift.remaining_tests :
  ∀ M : Model.{u}, ¬ IU881.Printed M →
    AD M ∧ ¬ Fair M (fun _ => False) ∧
      (lostRow M ∨ newConstant M ∨ commonLower M ∨ BadSections M))

#print IU881.Printed
#print IU881.rigidity
#print IU881.cancellation
#print IU881.outer
#print IU881.coins
#print IU881.RK
#print IU881.Fair
#print IU881.hasMatching
#print IU881.Shift.shiftGraph
#print IU881.Shift.lostRow
#print IU881.Shift.newConstant
#print IU881.Shift.commonLower
#print IU881.BadSections
#check IU881.Shift.edge
#print axioms IU881.Shift.edge
#check IU881.Shift.partialBij
#print axioms IU881.Shift.partialBij
#check IU881.Shift.perm
#print axioms IU881.Shift.perm
#check IU881.Shift.agrees
#print axioms IU881.Shift.agrees
#check IU881.Shift.exch
#print axioms IU881.Shift.exch
#check IU881.Shift.exch_inv
#print axioms IU881.Shift.exch_inv
#check IU881.Shift.exch_lt
#print axioms IU881.Shift.exch_lt
#check IU881.Shift.implement
#print axioms IU881.Shift.implement
#check IU881.Shift.perm_insert
#print axioms IU881.Shift.perm_insert
#check IU881.Shift.perm_exists
#print axioms IU881.Shift.perm_exists
#check IU881.Shift.same
#print axioms IU881.Shift.same
#check IU881.Shift.same.rev
#print axioms IU881.Shift.same.rev
#check IU881.Shift.same.chain
#print axioms IU881.Shift.same.chain
#check IU881.Shift.same.mono
#print axioms IU881.Shift.same.mono
#check IU881.Shift.word_eq
#print axioms IU881.Shift.word_eq
#check IU881.Shift.pre
#print axioms IU881.Shift.pre
#check IU881.Shift.pre_ext
#print axioms IU881.Shift.pre_ext
#check IU881.Shift.pre_same
#print axioms IU881.Shift.pre_same
#check IU881.Shift.same.carry
#print axioms IU881.Shift.same.carry
#check IU881.Shift.fit
#print axioms IU881.Shift.fit
#check IU881.Shift.projected
#print axioms IU881.Shift.projected
#check IU881.Shift.projected_mem
#print axioms IU881.Shift.projected_mem
#check IU881.Shift.turn
#print axioms IU881.Shift.turn
#check IU881.Shift.turn_sub
#print axioms IU881.Shift.turn_sub
#check IU881.Shift.turn_bit
#print axioms IU881.Shift.turn_bit
#check IU881.Shift.turn_inj
#print axioms IU881.Shift.turn_inj
#check IU881.Shift.turn_seen
#print axioms IU881.Shift.turn_seen
#check IU881.Shift.projected_budget
#print axioms IU881.Shift.projected_budget
#check IU881.Shift.front
#print axioms IU881.Shift.front
#check IU881.Shift.alive
#print axioms IU881.Shift.alive
#check IU881.Shift.left
#print axioms IU881.Shift.left
#check IU881.Shift.canonical
#print axioms IU881.Shift.canonical
#check IU881.Shift.frontD
#print axioms IU881.Shift.frontD
#check IU881.Shift.canD
#print axioms IU881.Shift.canD
#check IU881.Shift.move_left
#print axioms IU881.Shift.move_left
#check IU881.Shift.left_iff
#print axioms IU881.Shift.left_iff
#check IU881.Shift.same_next
#print axioms IU881.Shift.same_next
#check IU881.Shift.continue_path
#print axioms IU881.Shift.continue_path
#check IU881.Shift.canonical_exists
#print axioms IU881.Shift.canonical_exists
#check IU881.Shift.can_unique
#print axioms IU881.Shift.can_unique
#check IU881.Shift.path
#print axioms IU881.Shift.path
#check IU881.Shift.path_mem
#print axioms IU881.Shift.path_mem
#check IU881.Shift.path_live
#print axioms IU881.Shift.path_live
#check IU881.Shift.related
#print axioms IU881.Shift.related
#check IU881.Shift.front_exists
#print axioms IU881.Shift.front_exists
#check IU881.Shift.path_witness
#print axioms IU881.Shift.path_witness
#check IU881.Shift.transport
#print axioms IU881.Shift.transport
#check IU881.Shift.flipEdges
#print axioms IU881.Shift.flipEdges
#check IU881.Shift.flip_edge
#print axioms IU881.Shift.flip_edge
#check IU881.Shift.fair_transport
#print axioms IU881.Shift.fair_transport
#check IU881.Shift.index_nat
#print axioms IU881.Shift.index_nat
#check IU881.Shift.norm_index
#print axioms IU881.Shift.norm_index
#check IU881.Shift.rowEdges
#print axioms IU881.Shift.rowEdges
#check IU881.Shift.row_edge
#print axioms IU881.Shift.row_edge
#check IU881.Shift.row_partial
#print axioms IU881.Shift.row_partial
#check IU881.Shift.row_related
#print axioms IU881.Shift.row_related
#check IU881.Shift.shiftDegree
#print axioms IU881.Shift.shiftDegree
#check IU881.Shift.shiftV
#print axioms IU881.Shift.shiftV
#check IU881.Shift.shift_deg
#print axioms IU881.Shift.shift_deg
#check IU881.Shift.absorb
#print axioms IU881.Shift.absorb
#check IU881.Shift.shiftAt
#print axioms IU881.Shift.shiftAt
#check IU881.Shift.shiftAtV
#print axioms IU881.Shift.shiftAtV
#check IU881.Shift.shiftVector
#print axioms IU881.Shift.shiftVector
#check IU881.Shift.shiftVectorV
#print axioms IU881.Shift.shiftVectorV
#check IU881.Shift.shiftVector_maps
#print axioms IU881.Shift.shiftVector_maps
#check IU881.Shift.shiftGraph
#print axioms IU881.Shift.shiftGraph
#check IU881.Shift.shift_maps
#print axioms IU881.Shift.shift_maps
#check IU881.Shift.shift_rel
#print axioms IU881.Shift.shift_rel
#check IU881.Shift.shifted_law
#print axioms IU881.Shift.shifted_law
#check IU881.Shift.matched_realization
#print axioms IU881.Shift.matched_realization
#check IU881.Shift.no_failed_lift
#print axioms IU881.Shift.no_failed_lift
#check IU881.Shift.matched_cancellation
#print axioms IU881.Shift.matched_cancellation
#check IU881.Shift.missing
#print axioms IU881.Shift.missing
#check IU881.Shift.necessary_failure
#print axioms IU881.Shift.necessary_failure
#check IU881.Shift.tested
#print axioms IU881.Shift.tested
#check IU881.Shift.row_game
#print axioms IU881.Shift.row_game
#check IU881.Shift.tape_of_bits
#print axioms IU881.Shift.tape_of_bits
#check IU881.Shift.first_run
#print axioms IU881.Shift.first_run
#check IU881.Shift.second_run
#print axioms IU881.Shift.second_run
#check IU881.Shift.uniform_position
#print axioms IU881.Shift.uniform_position
#check IU881.Shift.readsAt
#print axioms IU881.Shift.readsAt
#check IU881.Shift.captures
#print axioms IU881.Shift.captures
#check IU881.Shift.readsD
#print axioms IU881.Shift.readsD
#check IU881.Shift.capturesD
#print axioms IU881.Shift.capturesD
#check IU881.Shift.query
#print axioms IU881.Shift.query
#check IU881.Shift.query_mem
#print axioms IU881.Shift.query_mem
#check IU881.Shift.pinned
#print axioms IU881.Shift.pinned
#check IU881.Shift.pinned_maps
#print axioms IU881.Shift.pinned_maps
#check IU881.Shift.pinned_read
#print axioms IU881.Shift.pinned_read
#check IU881.Shift.lostRow
#print axioms IU881.Shift.lostRow
#check IU881.Shift.capture_or_loss
#print axioms IU881.Shift.capture_or_loss
#check IU881.Shift.realizes
#print axioms IU881.Shift.realizes
#check IU881.Shift.through_target
#print axioms IU881.Shift.through_target
#check IU881.Shift.parameter
#print axioms IU881.Shift.parameter
#check IU881.Shift.parameter_test
#print axioms IU881.Shift.parameter_test
#check IU881.Shift.avoids_on_row
#print axioms IU881.Shift.avoids_on_row
#check IU881.Shift.extra
#print axioms IU881.Shift.extra
#check IU881.Shift.shared_test
#print axioms IU881.Shift.shared_test
#check IU881.Shift.wiring
#print axioms IU881.Shift.wiring
#check IU881.Shift.wiring_edge
#print axioms IU881.Shift.wiring_edge
#check IU881.Shift.row_test
#print axioms IU881.Shift.row_test
#check IU881.Shift.pair_test
#print axioms IU881.Shift.pair_test
#check IU881.Shift.newConstant
#print axioms IU881.Shift.newConstant
#check IU881.Shift.commonLower
#print axioms IU881.Shift.commonLower
#check IU881.Shift.parameter_or_constant
#print axioms IU881.Shift.parameter_or_constant
#check IU881.Shift.duplicate_row
#print axioms IU881.Shift.duplicate_row
#check IU881.Shift.position
#print axioms IU881.Shift.position
#check IU881.Shift.positionN
#print axioms IU881.Shift.positionN
#check IU881.Shift.position_spec
#print axioms IU881.Shift.position_spec
#check IU881.Shift.choose_positions
#print axioms IU881.Shift.choose_positions
#check IU881.Shift.analyze_missing
#print axioms IU881.Shift.analyze_missing
#check IU881.Shift.singletonList
#print axioms IU881.Shift.singletonList
#check IU881.Shift.singleton_ok
#print axioms IU881.Shift.singleton_ok
#check IU881.Shift.only_index
#print axioms IU881.Shift.only_index
#check IU881.Shift.singleton_read
#print axioms IU881.Shift.singleton_read
#check IU881.Shift.slice_to_loss
#print axioms IU881.Shift.slice_to_loss
#check IU881.Shift.rigidity_obstruction
#print axioms IU881.Shift.rigidity_obstruction
#check IU881.Shift.remaining_tests
#print axioms IU881.Shift.remaining_tests
