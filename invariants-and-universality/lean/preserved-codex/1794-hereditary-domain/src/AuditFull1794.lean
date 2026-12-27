import IUFullNameProducer1794

set_option autoImplicit false
set_option warningAsError true
open IU1794.Extension.Internal.Ordinary.Total
open Lean

#print axioms IU1794.Extension.Internal.Ordinary.Total.Obj
#print axioms IU1794.Extension.Internal.Ordinary.Total.Trans
#print axioms IU1794.Extension.Internal.Ordinary.Total.pair_down
#print axioms IU1794.Extension.Internal.Ordinary.Total.pair_lt
#print axioms IU1794.Extension.Internal.Ordinary.Total.name_congr
#print axioms IU1794.Extension.Internal.Ordinary.Total.children
#print axioms IU1794.Extension.Internal.Ordinary.Total.child
#print axioms IU1794.Extension.Internal.Ordinary.Total.intro_name
#print axioms IU1794.Extension.Internal.Ordinary.Total.eval_congr
#print axioms IU1794.Extension.Internal.Ordinary.Total.eval_edge
#print axioms IU1794.Extension.Internal.Ordinary.Total.in_extension
#print axioms IU1794.Extension.Internal.Ordinary.Total.trans_extension
#print axioms IU1794.Extension.Internal.Ordinary.Total.OrderCode
#print axioms IU1794.Extension.Internal.Ordinary.Total.OrderCode.inside
#print axioms IU1794.Extension.Internal.Ordinary.Total.OrderCode.inj
#print axioms IU1794.Extension.Internal.Ordinary.Total.Reflects
#print axioms IU1794.Extension.Internal.Ordinary.Total.positive_reflects
#print axioms IU1794.Extension.Internal.Ordinary.Total.cohen_reflects
#print axioms IU1794.Extension.Internal.Ordinary.Total.tree
#print axioms IU1794.Extension.Internal.Ordinary.Total.tree_unfold
#print axioms IU1794.Extension.Internal.Ordinary.Total.pack
#print axioms IU1794.Extension.Internal.Ordinary.Total.Principal
#print axioms IU1794.Extension.Internal.Ordinary.Total.pack_mem
#print axioms IU1794.Extension.Internal.Ordinary.Total.principal_tree
#print axioms IU1794.Extension.Internal.Ordinary.Total.pack_name
#print axioms IU1794.Extension.Internal.Ordinary.Total.pack_tree
#print axioms IU1794.Extension.Internal.Ordinary.Total.selected
#print axioms IU1794.Extension.Internal.Ordinary.Total.interpret
#print axioms IU1794.Extension.Internal.Ordinary.Total.interpret_mem
#print axioms IU1794.Extension.Internal.Ordinary.Total.GroundTree
#print axioms IU1794.Extension.Internal.Ordinary.Total.selected_image
#print axioms IU1794.Extension.Internal.Ordinary.Total.ground_tree
#print axioms IU1794.Extension.Internal.Ordinary.Total.value_pack
#print axioms IU1794.Extension.Internal.Ordinary.Total.value_tree
#print axioms IU1794.Extension.Internal.Ordinary.Total.full_range
#print axioms IU1794.Extension.Internal.Ordinary.Total.value_pair
#print axioms IU1794.Extension.Internal.Ordinary.Total.Term
#print axioms IU1794.Extension.Internal.Ordinary.Total.Formula
#print axioms IU1794.Extension.Internal.Ordinary.Total.Term.first
#print axioms IU1794.Extension.Internal.Ordinary.Total.Ground
#print axioms IU1794.Extension.Internal.Ordinary.Total.Ground.single
#print axioms IU1794.Extension.Internal.Ordinary.Total.Ground.ordered
#print axioms IU1794.Extension.Internal.Ordinary.Total.Ground.adjoin
#print axioms IU1794.Extension.Internal.Ordinary.Total.tag3
#print axioms IU1794.Extension.Internal.Ordinary.Total.Rel
#print axioms IU1794.Extension.Internal.Ordinary.Total.Match
#print axioms IU1794.Extension.Internal.Ordinary.Total.Good
#print axioms IU1794.Extension.Internal.Ordinary.Total.Rel.flip
#print axioms IU1794.Extension.Internal.Ordinary.Total.Rel.move
#print axioms IU1794.Extension.Internal.Ordinary.Total.Match.move
#print axioms IU1794.Extension.Internal.Ordinary.Total.Match.extend
#print axioms IU1794.Extension.Internal.Ordinary.Total.Fixed
#print axioms IU1794.Extension.Internal.Ordinary.Total.fixed
#print axioms IU1794.Extension.Internal.Ordinary.Total.pick_sup
#print axioms IU1794.Extension.Internal.Ordinary.Total.refine_iff
#print axioms IU1794.Extension.Internal.Ordinary.Total.below_iff
#print axioms IU1794.Extension.Internal.Ordinary.Total.child_mem
#print axioms IU1794.Extension.Internal.Ordinary.Total.principal_at
#print axioms IU1794.Extension.Internal.Ordinary.Total.match_iff
#print axioms IU1794.Extension.Internal.Ordinary.Total.fixed_beq
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.bound
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.directed
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.hit_inf
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.decide_ground
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.decide
#print axioms IU1794.Extension.Internal.Ordinary.Total.Possible
#print axioms IU1794.Extension.Internal.Ordinary.Total.Failure
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.possible
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.witness
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.sub_truth
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.atom
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.atom_mem
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.atoms
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.set_atoms
#print axioms IU1794.Extension.Internal.Ordinary.Total.Possible.move
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.member
#print axioms IU1794.Extension.Internal.Ordinary.Total.Refines
#print axioms IU1794.Extension.Internal.Ordinary.Total.Spread
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.spread
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.sub_name
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.sub_value
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.keep
#print axioms IU1794.Extension.Internal.Ordinary.Total.Possible.condition
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.nice
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.constant_family
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.power_name
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.powers
#print axioms IU1794.Extension.Internal.Ordinary.Total.Double
#print axioms IU1794.Extension.Internal.Ordinary.Total.Double.exists
#print axioms IU1794.Extension.Internal.Ordinary.Total.Double.congr
#print axioms IU1794.Extension.Internal.Ordinary.Total.Double.name
#print axioms IU1794.Extension.Internal.Ordinary.Total.Double.value
#print axioms IU1794.Extension.Internal.Ordinary.Total.PK
#print axioms IU1794.Extension.Internal.Ordinary.Total.PK.congr
#print axioms IU1794.Extension.Internal.Ordinary.Total.PK.name
#print axioms IU1794.Extension.Internal.Ordinary.Total.PK.value
#print axioms IU1794.Extension.Internal.Ordinary.Total.pair_pool
#print axioms IU1794.Extension.Internal.Ordinary.Total.Cartesian
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.product_name
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.products
#print axioms IU1794.Extension.Internal.Ordinary.Total.Env
#print axioms IU1794.Extension.Internal.Ordinary.Total.Valid
#print axioms IU1794.Extension.Internal.Ordinary.Total.values
#print axioms IU1794.Extension.Internal.Ordinary.Total.put
#print axioms IU1794.Extension.Internal.Ordinary.Total.Stable
#print axioms IU1794.Extension.Internal.Ordinary.Total.Test
#print axioms IU1794.Extension.Internal.Ordinary.Total.relDef
#print axioms IU1794.Extension.Internal.Ordinary.Total.posDef
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.eqTest
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.memTest
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.andTest
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.notTest
#print axioms IU1794.Extension.Internal.Ordinary.Total.Test.congr
#print axioms IU1794.Extension.Internal.Ordinary.Total.put_congr
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.orTest
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.impTest
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.someTest
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.allTest
#print axioms IU1794.Extension.Internal.Ordinary.Total.double_iff
#print axioms IU1794.Extension.Internal.Ordinary.Total.ordered_iff
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.doubleTest
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.pairTest
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.edgeTest
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.functionTest
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.function_name
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.functions
#print axioms IU1794.Extension.Internal.Ordinary.Total.Collection
#print axioms IU1794.Extension.Internal.Ordinary.Total.Node
#print axioms IU1794.Extension.Internal.Ordinary.Total.Certificate
#print axioms IU1794.Extension.Internal.Ordinary.Total.Reaches
#print axioms IU1794.Extension.Internal.Ordinary.Total.both
#print axioms IU1794.Extension.Internal.Ordinary.Total.reaches
#print axioms IU1794.Extension.Internal.Ordinary.Total.Node.extend
#print axioms IU1794.Extension.Internal.Ordinary.Total.Certificate.node
#print axioms IU1794.Extension.Internal.Ordinary.Total.Certificate.join
#print axioms IU1794.Extension.Internal.Ordinary.Total.Certificate.add
#print axioms IU1794.Extension.Internal.Ordinary.Total.Certificate.interprets
#print axioms IU1794.Extension.Internal.Ordinary.Total.make_node
#print axioms IU1794.Extension.Internal.Ordinary.Total.check_graph
#print axioms IU1794.Extension.Internal.Ordinary.Total.old_included
#print axioms IU1794.Extension.Internal.Ordinary.Total.Separated
#print axioms IU1794.Extension.Internal.Ordinary.Total.coequal
#print axioms IU1794.Extension.Internal.Ordinary.Total.Point
#print axioms IU1794.Extension.Internal.Ordinary.Total.repr
#print axioms IU1794.Extension.Internal.Ordinary.Total.repr_mem
#print axioms IU1794.Extension.Internal.Ordinary.Total.repr_all
#print axioms IU1794.Extension.Internal.Ordinary.Total.repr_inj
#print axioms IU1794.Extension.Internal.Ordinary.Total.pointOrder
#print axioms IU1794.Extension.Internal.Ordinary.Total.point_code
#print axioms IU1794.Extension.Internal.Ordinary.Total.regular_reflects
#print axioms IU1794.Extension.Internal.Ordinary.Total.of_order
#print axioms IU1794.Extension.Internal.Ordinary.Total.DenseImages
#print axioms IU1794.Extension.Internal.Ordinary.Total.densePositive
#print axioms IU1794.Extension.Internal.Ordinary.Total.denseRegular
#print axioms IU1794.Extension.Internal.Ordinary.Total.DenseImages.below
#print axioms IU1794.Extension.Internal.Ordinary.Total.splitWeights
#print axioms IU1794.Extension.Internal.Ordinary.Total.principal_split
#print axioms IU1794.Extension.Internal.Ordinary.Total.interpret_split
#print axioms IU1794.Extension.Internal.Ordinary.Total.split_eq
#print axioms IU1794.Extension.Internal.Ordinary.Total.Supported
#print axioms IU1794.Extension.Internal.Ordinary.Total.Supported.lift
#print axioms IU1794.Extension.Internal.Ordinary.Total.transport_eq
#print axioms IU1794.Extension.Internal.Ordinary.Total.transport_mem
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.mixed_atoms
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.supported_range
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.cartesian_value
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.powers_test
#print axioms IU1794.Extension.Internal.Ordinary.Total.slots
#print axioms IU1794.Extension.Internal.Ordinary.Total.slots_congr
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.select
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.checks
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.generic_mem
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.capture
#print axioms IU1794.Extension.Internal.Ordinary.Total.Reads
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.readTest
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.reading
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.power_bound
#print axioms IU1794.Extension.Internal.Ordinary.Total.Composite
#print axioms IU1794.Extension.Internal.Ordinary.Total.composite_pair
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bound.compTest
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.compose
#print axioms IU1794.Extension.Internal.Ordinary.Total.Pull
#print axioms IU1794.Extension.Internal.Ordinary.Total.Ground.power_le
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.power_comparison
#print axioms IU1794.Extension.Internal.Ordinary.Total.Mark
#print axioms IU1794.Extension.Internal.Ordinary.Total.Bad
#print axioms IU1794.Extension.Internal.Ordinary.Total.Mark.down
#print axioms IU1794.Extension.Internal.Ordinary.Total.Below
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.below_function
#print axioms IU1794.Extension.Internal.Ordinary.Total.Fill
#print axioms IU1794.Extension.Internal.Ordinary.Total.Decision
#print axioms IU1794.Extension.Internal.Ordinary.Total.fill_iff
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.decision
#print axioms IU1794.Extension.Internal.Ordinary.Total.Enumeration
#print axioms IU1794.Extension.Internal.Ordinary.Total.Enumeration.inside
#print axioms IU1794.Extension.Internal.Ordinary.Total.piece
#print axioms IU1794.Extension.Internal.Ordinary.Total.Decision.partition
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.partitions
#print axioms IU1794.Extension.Internal.Ordinary.Total.keys
#print axioms IU1794.Extension.Internal.Ordinary.Total.keys_enum
#print axioms IU1794.Extension.Internal.Ordinary.Total.ordinal_enum
#print axioms IU1794.Extension.Internal.Ordinary.Total.Spaces
#print axioms IU1794.Extension.Internal.Ordinary.Total.FullSpaces
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.spaces
#print axioms IU1794.Extension.Internal.Ordinary.Total.Spaces.AtPoint
#print axioms IU1794.Extension.Internal.Ordinary.Total.Spaces.Runs
#print axioms IU1794.Extension.Internal.Ordinary.Total.Spaces.Row
#print axioms IU1794.Extension.Internal.Ordinary.Total.Spaces.Arrays
#print axioms IU1794.Extension.Internal.Ordinary.Total.Spaces.Families
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.range
#print axioms IU1794.Extension.Internal.Ordinary.Total.widen
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.same_length
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.omission
#print axioms IU1794.Extension.Internal.Ordinary.Total.OrdinalDomain
#print axioms IU1794.Extension.Internal.Ordinary.Total.ordinal_member
#print axioms IU1794.Extension.Internal.Ordinary.Total.ordinal_domain
#print axioms IU1794.Extension.Internal.Ordinary.Total.First
#print axioms IU1794.Extension.Internal.Ordinary.Total.first_test
#print axioms IU1794.Extension.Internal.Ordinary.Total.OrdinalDomain.first
#print axioms IU1794.Extension.Internal.Ordinary.Total.OrdinalDomain.unique
#print axioms IU1794.Extension.Internal.Ordinary.Total.Closed
#print axioms IU1794.Extension.Internal.Ordinary.Total.closed_test
#print axioms IU1794.Extension.Internal.Ordinary.Total.Switch
#print axioms IU1794.Extension.Internal.Ordinary.Total.switch_test
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.maximal
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.switching
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.bijection
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.power_bijection
#print axioms IU1794.Extension.Internal.Ordinary.Total.Expanded
#print axioms IU1794.Extension.Internal.Ordinary.Total.Record
#print axioms IU1794.Extension.Internal.Ordinary.Total.Recorded
#print axioms IU1794.Extension.Internal.Ordinary.Total.Expanded.extend
#print axioms IU1794.Extension.Internal.Ordinary.Total.Record.node
#print axioms IU1794.Extension.Internal.Ordinary.Total.Record.join
#print axioms IU1794.Extension.Internal.Ordinary.Total.Record.add
#print axioms IU1794.Extension.Internal.Ordinary.Total.expanded_node
#print axioms IU1794.Extension.Internal.Ordinary.Total.expansion_record
#print axioms IU1794.Extension.Internal.Ordinary.Total.expansion
#print axioms IU1794.Extension.Internal.Ordinary.Total.expansion_mem
#print axioms IU1794.Extension.Internal.Ordinary.Total.Record.agree
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.expanded
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.expanded_range
#print axioms IU1794.Extension.Internal.Ordinary.Total.orderGraph
#print axioms IU1794.Extension.Internal.Ordinary.Total.raw_order
#print axioms IU1794.Extension.Internal.Ordinary.Total.raw_tree
#print axioms IU1794.Extension.Internal.Ordinary.Total.raw_expansion
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.raw_range
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.raw_read
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.raw_atoms
#print axioms IU1794.Extension.Internal.Ordinary.Total.Producer
#print axioms IU1794.Extension.Internal.Ordinary.Total.Context.producer
#print axioms IU1794.Extension.Internal.Ordinary.Total.hereditary_domain_17_9_4
#print axioms IU1794.Extension.Internal.Ordinary.Total.Original
#print axioms IU1794.Extension.Internal.Ordinary.Total.original
#print axioms IU1794.Extension.Internal.Ordinary.Total.FaceDomain
#print axioms IU1794.Extension.Internal.Ordinary.Total.Producer.face_spaces
#print axioms IU1794.Extension.Internal.Ordinary.Total.PresentedAxes
#print axioms IU1794.Extension.Internal.Ordinary.Total.axes
#print axioms IU1794.Extension.Internal.Ordinary.Total.add_axes
#print axioms IU1794.Extension.Internal.Ordinary.Total.presented_face_domains_17_9_4
#check @hereditary_domain_17_9_4
#check @presented_face_domains_17_9_4
#check @Context.raw_range
#check @Context.raw_read
#check @Context.raw_atoms
#check @Context.expanded_range
#check @Context.power_bijection
#check @Context.partitions
#check @Producer.face_spaces
#check @Context.omission
#check @Context.same_length
#check @IU1794.Extension.Internal.Ordinary.ordinary_sets_17_9_4
#check @IU1794.Extension.Internal.Full.face_domain_17_9_4
#print Ground
#print Collection
#print Separated
#print Producer
#print Original
#print PresentedAxes
#print FaceDomain
#print FullSpaces
run_cmd do
  let env ← getEnv
  for n in env.header.moduleNames do
    IO.println s!"module\t{n}"
