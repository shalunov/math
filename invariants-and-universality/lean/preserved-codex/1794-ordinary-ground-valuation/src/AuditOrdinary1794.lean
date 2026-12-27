import IUOrdinarySets1794

set_option autoImplicit false
set_option warningAsError true
open IU1794.Extension.Internal.Ordinary
open Lean

#print axioms IU1794.Extension.Internal.Ordinary.old
#print axioms IU1794.Extension.Internal.Ordinary.base
#print axioms IU1794.Extension.Internal.Ordinary.old_mem
#print axioms IU1794.Extension.Internal.Ordinary.base_mem
#print axioms IU1794.Extension.Internal.Ordinary.eval
#print axioms IU1794.Extension.Internal.Ordinary.eval_mem
#print axioms IU1794.Extension.Internal.Ordinary.eval_check
#print axioms IU1794.Extension.Internal.Ordinary.Closed
#print axioms IU1794.Extension.Internal.Ordinary.closed
#print axioms IU1794.Extension.Internal.Ordinary.Closed.down
#print axioms IU1794.Extension.Internal.Ordinary.Chart
#print axioms IU1794.Extension.Internal.Ordinary.Chart.evaluated
#print axioms IU1794.Extension.Internal.Ordinary.Chart.names
#print axioms IU1794.Extension.Internal.Ordinary.Chart.checkRef
#print axioms IU1794.Extension.Internal.Ordinary.Chart.eq
#print axioms IU1794.Extension.Internal.Ordinary.Chart.mem
#print axioms IU1794.Extension.Internal.Ordinary.Chart.pair
#print axioms IU1794.Extension.Internal.Ordinary.Chart.oldPair
#print axioms IU1794.Extension.Internal.Ordinary.Chart.oldMem
#print axioms IU1794.Extension.Internal.Ordinary.Chart.oldEq
#print axioms IU1794.Extension.Internal.Ordinary.Slots
#print axioms IU1794.Extension.Internal.Ordinary.Slots.cond
#print axioms IU1794.Extension.Internal.Ordinary.Slots.child
#print axioms IU1794.Extension.Internal.Ordinary.Slots.entry
#print axioms IU1794.Extension.Internal.Ordinary.Slots.select
#print axioms IU1794.Extension.Internal.Ordinary.Slots.lt
#print axioms IU1794.Extension.Internal.Ordinary.key
#print axioms IU1794.Extension.Internal.Ordinary.val
#print axioms IU1794.Extension.Internal.Ordinary.val_aux
#print axioms IU1794.Extension.Internal.Ordinary.val_congr
#print axioms IU1794.Extension.Internal.Ordinary.val_mem
#print axioms IU1794.Extension.Internal.Ordinary.Hereditary
#print axioms IU1794.Extension.Internal.Ordinary.extension
#print axioms IU1794.Extension.Internal.Ordinary.extension_mem
#print axioms IU1794.Extension.Internal.Ordinary.Entry
#print axioms IU1794.Extension.Internal.Ordinary.encode
#print axioms IU1794.Extension.Internal.Ordinary.Coding
#print axioms IU1794.Extension.Internal.Ordinary.coding
#print axioms IU1794.Extension.Internal.Ordinary.Chart.key_inj
#print axioms IU1794.Extension.Internal.Ordinary.Chart.code_mem
#print axioms IU1794.Extension.Internal.Ordinary.Chart.hereditary
#print axioms IU1794.Extension.Internal.Ordinary.Chart.val_encode
#print axioms IU1794.Extension.Internal.Ordinary.Chart.eval_in
#print axioms IU1794.Extension.Internal.Ordinary.Chart.base_in
#print axioms IU1794.Extension.Internal.Ordinary.Faithful
#print axioms IU1794.Extension.Internal.Ordinary.faithful_positive
#print axioms IU1794.Extension.Internal.Ordinary.faithful_regular
#print axioms IU1794.Extension.Internal.Ordinary.SmallSlots
#print axioms IU1794.Extension.Internal.Ordinary.readName
#print axioms IU1794.Extension.Internal.Ordinary.Reading
#print axioms IU1794.Extension.Internal.Ordinary.reading
#print axioms IU1794.Extension.Internal.Ordinary.read_mem
#print axioms IU1794.Extension.Internal.Ordinary.Chart.oldEntry
#print axioms IU1794.Extension.Internal.Ordinary.Chart.eval_read
#print axioms IU1794.Extension.Internal.Ordinary.Chart.range
#print axioms IU1794.Extension.Internal.Ordinary.Chart.universeEq
#print axioms IU1794.Extension.Internal.Ordinary.carrierCode
#print axioms IU1794.Extension.Internal.Ordinary.orderCode
#print axioms IU1794.Extension.Internal.Ordinary.pick
#print axioms IU1794.Extension.Internal.Ordinary.filterName
#print axioms IU1794.Extension.Internal.Ordinary.GroundGeneric
#print axioms IU1794.Extension.Internal.Ordinary.of_eq
#print axioms IU1794.Extension.Internal.Ordinary.generic
#print axioms IU1794.Extension.Internal.Ordinary.Link
#print axioms IU1794.Extension.Internal.Ordinary.axisSet
#print axioms IU1794.Extension.Internal.Ordinary.segment
#print axioms IU1794.Extension.Internal.Ordinary.Link.same
#print axioms IU1794.Extension.Internal.Ordinary.Link.down
#print axioms IU1794.Extension.Internal.Ordinary.Link.graph_mem
#print axioms IU1794.Extension.Internal.Ordinary.Link.product_mem
#print axioms IU1794.Extension.Internal.Ordinary.Link.funSpace
#print axioms IU1794.Extension.Internal.Ordinary.Link.subsets
#print axioms IU1794.Extension.Internal.Ordinary.Link.oldOrd
#print axioms IU1794.Extension.Internal.Ordinary.Link.oldAxis
#print axioms IU1794.Extension.Internal.Ordinary.Link.oldKey
#print axioms IU1794.Extension.Internal.Ordinary.Sizes
#print axioms IU1794.Extension.Internal.Ordinary.Link.continuum_iff
#print axioms IU1794.Extension.Internal.Ordinary.Link.initial_iff
#print axioms IU1794.Extension.Internal.Ordinary.Link.sizes
#print axioms IU1794.Extension.Internal.Ordinary.View
#print axioms IU1794.Extension.Internal.Ordinary.view
#print axioms IU1794.Extension.Internal.Ordinary.View.AtPoint
#print axioms IU1794.Extension.Internal.Ordinary.View.Runs
#print axioms IU1794.Extension.Internal.Ordinary.View.Row
#print axioms IU1794.Extension.Internal.Ordinary.View.Arrays
#print axioms IU1794.Extension.Internal.Ordinary.View.Families
#print axioms IU1794.Extension.Internal.Ordinary.Link.runs
#print axioms IU1794.Extension.Internal.Ordinary.Link.arrays
#print axioms IU1794.Extension.Internal.Ordinary.Link.families
#print axioms IU1794.Extension.Internal.Ordinary.Link.row
#print axioms IU1794.Extension.Internal.Ordinary.axis_mem
#print axioms IU1794.Extension.Internal.Ordinary.Exact
#print axioms IU1794.Extension.Internal.Ordinary.Link.points
#print axioms IU1794.Extension.Internal.Ordinary.Link.faces
#print axioms IU1794.Extension.Internal.Ordinary.Link.lists
#print axioms IU1794.Extension.Internal.Ordinary.Link.exact
#print axioms IU1794.Extension.Internal.Ordinary.Hit
#print axioms IU1794.Extension.Internal.Ordinary.Reflection
#print axioms IU1794.Extension.Internal.Ordinary.reflection
#print axioms IU1794.Extension.Internal.Ordinary.Arity
#print axioms IU1794.Extension.Internal.Ordinary.arities
#print axioms IU1794.Extension.Internal.Ordinary.Result
#print axioms IU1794.Extension.Internal.Ordinary.Continuum
#print axioms IU1794.Extension.Internal.Ordinary.Evaluation
#print axioms IU1794.Extension.Internal.Ordinary.evaluate_all
#print axioms IU1794.Extension.Internal.Ordinary.BooleanCase
#print axioms IU1794.Extension.Internal.Ordinary.column
#print axioms IU1794.Extension.Internal.Ordinary.CohenColumns
#print axioms IU1794.Extension.Internal.Ordinary.CohenCase
#print axioms IU1794.Extension.Internal.Ordinary.boolean
#print axioms IU1794.Extension.Internal.Ordinary.cohen
#print axioms IU1794.Extension.Internal.Ordinary.ordinary_valuation_17_9_4
#print axioms IU1794.Extension.Internal.Ordinary.evalAt
#print axioms IU1794.Extension.Internal.Ordinary.IsName
#print axioms IU1794.Extension.Internal.Ordinary.byNames
#print axioms IU1794.Extension.Internal.Ordinary.evalAt_mem
#print axioms IU1794.Extension.Internal.Ordinary.isName
#print axioms IU1794.Extension.Internal.Ordinary.Tracks
#print axioms IU1794.Extension.Internal.Ordinary.agree
#print axioms IU1794.Extension.Internal.Ordinary.byNames_eq
#print axioms IU1794.Extension.Internal.Ordinary.SetGeneric
#print axioms IU1794.Extension.Internal.Ordinary.orderSet
#print axioms IU1794.Extension.Internal.Ordinary.ordinalLabel
#print axioms IU1794.Extension.Internal.Ordinary.old_lt
#print axioms IU1794.Extension.Internal.Ordinary.separates
#print axioms IU1794.Extension.Internal.Ordinary.order_trace
#print axioms IU1794.Extension.Internal.Ordinary.denseCode
#print axioms IU1794.Extension.Internal.Ordinary.meets_trace
#print axioms IU1794.Extension.Internal.Ordinary.recover
#print axioms IU1794.Extension.Internal.Ordinary.GenericSet
#print axioms IU1794.Extension.Internal.Ordinary.U
#print axioms IU1794.Extension.Internal.Ordinary.present_filter
#print axioms IU1794.Extension.Internal.Ordinary.HasContinuum
#print axioms IU1794.Extension.Internal.Ordinary.Minimum
#print axioms IU1794.Extension.Internal.Ordinary.real_test
#print axioms IU1794.Extension.Internal.Ordinary.exact_transport
#print axioms IU1794.Extension.Internal.Ordinary.minimum
#print axioms IU1794.Extension.Internal.Ordinary.Bridge
#print axioms IU1794.Extension.Internal.Ordinary.BySets
#print axioms IU1794.Extension.Internal.Ordinary.by_sets
#print axioms IU1794.Extension.Internal.Ordinary.by_boolean
#print axioms IU1794.Extension.Internal.Ordinary.by_cohen
#print axioms IU1794.Extension.Internal.Ordinary.ordinary_sets_17_9_4
#check @ordinary_sets_17_9_4
#check @byNames_eq
#check @recover
#check @minimum
#check @ordinary_valuation_17_9_4
#check @IU1794.Extension.Internal.Full.face_domain_17_9_4
#check @Link.same
#check @Link.exact
#check @Chart.range
#check @Chart.val_encode
#check @Chart.eval_read
#check @reflection
run_cmd do
  let env ← getEnv
  for n in env.header.moduleNames do
    IO.println s!"module\t{n}"
