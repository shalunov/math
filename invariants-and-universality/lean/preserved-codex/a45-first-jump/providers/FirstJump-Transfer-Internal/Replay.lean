import FirstJump.Transfer.Internal

open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}} {y v m : Real M}

-- The receiving client expands both enumerators, the budget and literal inclusion.
theorem internal_transfer_client (d : TLe y v) (h : CommonTest y v) (p : RandomMinimum y m) :
    ∃ V W : Real M, (∃ f : Fn M, Computes (bit v) f ∧ Enumerates f V) ∧
      (∃ g : Fn M, Computes (bit (jump y)) g ∧ Enumerates g W) ∧
      (∀ i j, stretch (charge W i j) (S i) ≤ pow j) ∧
      ∀ i, OpenAt V i m ∧ ∀ t, OpenAt V i t → OpenAt W i t :=
  FirstJump.Transfer.Internal.transfer d h p

#print axioms internal_transfer_client
#check FirstJump.Transfer.Internal.transfer
#print axioms FirstJump.Transfer.Internal.transfer
#check FirstJump.Transfer.Internal.transfer_rational
#print axioms FirstJump.Transfer.Internal.transfer_rational
#check FirstJump.Transfer.Internal.transfer_twoTests
#print axioms FirstJump.Transfer.Internal.transfer_twoTests
#check FirstJump.Transfer.Internal.commonTest_iff
#print axioms FirstJump.Transfer.Internal.commonTest_iff
#check FirstJump.Transfer.Internal.transfer_names
#print axioms FirstJump.Transfer.Internal.transfer_names
#check FirstJump.Transfer.Internal.rational_name
#print axioms FirstJump.Transfer.Internal.rational_name
#check FirstJump.Transfer.Internal.rounded_pc
#print axioms FirstJump.Transfer.Internal.rounded_pc
#check FirstJump.Transfer.Internal.comparison
#print axioms FirstJump.Transfer.Internal.comparison
#check FirstJump.Transfer.Internal.bad_budget
#print axioms FirstJump.Transfer.Internal.bad_budget
#check FirstJump.Transfer.Internal.missed
#print axioms FirstJump.Transfer.Internal.missed
#check FirstJump.Transfer.Internal.clock_slope
#print axioms FirstJump.Transfer.Internal.clock_slope
#check FirstJump.Transfer.Internal.endpoint
#print axioms FirstJump.Transfer.Internal.endpoint
#check FirstJump.Transfer.Internal.interpolate_cross
#print axioms FirstJump.Transfer.Internal.interpolate_cross
#check FirstJump.Transfer.Internal.interpolate_unique
#print axioms FirstJump.Transfer.Internal.interpolate_unique
#check FirstJump.Transfer.Internal.evaluate
#print axioms FirstJump.Transfer.Internal.evaluate
#check FirstJump.Transfer.Internal.answer_below
#print axioms FirstJump.Transfer.Internal.answer_below
#check FirstJump.Transfer.Internal.exact_input
#print axioms FirstJump.Transfer.Internal.exact_input
#check FirstJump.Transfer.Internal.parameter
#print axioms FirstJump.Transfer.Internal.parameter
#check FirstJump.Transfer.Internal.tends
#print axioms FirstJump.Transfer.Internal.tends
#check FirstJump.Transfer.Internal.strict_prefix
#print axioms FirstJump.Transfer.Internal.strict_prefix
#check FirstJump.Transfer.Internal.hit
#print axioms FirstJump.Transfer.Internal.hit
#check FirstJump.Transfer.Internal.transport_pc
#print axioms FirstJump.Transfer.Internal.transport_pc
#check FirstJump.Transfer.Internal.mass6
#print axioms FirstJump.Transfer.Internal.mass6
#check FirstJump.Transfer.Internal.transport_budget
#print axioms FirstJump.Transfer.Internal.transport_budget
#check FirstJump.Transfer.Internal.moved_mono
#print axioms FirstJump.Transfer.Internal.moved_mono
#check FirstJump.Transfer.Internal.above_mono
#print axioms FirstJump.Transfer.Internal.above_mono
#check FirstJump.Transfer.Internal.common_mesh
#print axioms FirstJump.Transfer.Internal.common_mesh
#check FirstJump.Transfer.Internal.greedy
#print axioms FirstJump.Transfer.Internal.greedy
#check FirstJump.Transfer.Internal.shift_cost
#print axioms FirstJump.Transfer.Internal.shift_cost
#check FirstJump.Transfer.Internal.trace_pc
#print axioms FirstJump.Transfer.Internal.trace_pc
#check FirstJump.Transfer.Internal.trace_below
#print axioms FirstJump.Transfer.Internal.trace_below
#check FirstJump.Transfer.Internal.trace_lipschitz
#print axioms FirstJump.Transfer.Internal.trace_lipschitz
#check FirstJump.Transfer.Internal.trace_cauchy
#print axioms FirstJump.Transfer.Internal.trace_cauchy
#check FirstJump.Transfer.Internal.trace_limit
#print axioms FirstJump.Transfer.Internal.trace_limit
