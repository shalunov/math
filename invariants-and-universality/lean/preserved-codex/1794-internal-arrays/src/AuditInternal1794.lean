import IUInternalMissingFaces1794

set_option autoImplicit false
set_option warningAsError true

#check IU1794.face_applications
#check IU1794.FaceResult.omitDecoders
#check IU1794.Extension.missing_face_tables_17_9_4
#check IU1794.Extension.Internal.internal_missing_face_tables_17_9_4
#check IU1794.Extension.Internal.on_boolean
#check IU1794.Extension.Internal.on_cohen
#check IU1794.Extension.Internal.any_axes
#check IU1794.Extension.Internal.Domains.realize
#check IU1794.Extension.Internal.Domains.realize_ordinal
#check IU1794.Extension.Internal.Domains.world_iff
#check IU1794.Extension.Internal.Domains.universal_iff
#check IU1794.Extension.Internal.Domains.ordinal_iff
#check IU1794.Extension.Internal.Domains.familyIn_iff
#check IU1794.Extension.Internal.Domains.exact
#check IU1794.Extension.Internal.Domains.axis_exact
#check IU1794.Extension.Internal.Domains.point_exact
#check IU1794.Extension.Internal.Domains.face_exact
#check IU1794.Extension.Internal.collapse_space
#check IU1794.Extension.Internal.collapse_power
#check IU1794.Extension.Internal.present
#check IU1794.Extension.Internal.omega_type
#check IU1794.Extension.Internal.Interpretation.continuum_iff
#check IU1794.Extension.Internal.Interpretation.full_sets
#print IU1794.Extension.Internal.BooleanExtension
#print IU1794.Extension.Internal.CohenExtension
#print IU1794.Extension.Internal.Interpretation.Realization
#print IU1794.Extension.Internal.Domains.AtLength
#print IU1794.Extension.Internal.Domains.Exact
#print IU1794.Extension.Internal.Domains.OrdinalUniversal
#print IU1794.Extension.Internal.Domains.OrdinalCovers
#print IU1794.Extension.Internal.Domains.FamilyIn
#print IU1794.Extension.Internal.Domains.ReadsIn
#print IU1794.Extension.Internal.Domains.UniversalIn
#print IU1794.Extension.Internal.Domains.RunsIn
#print IU1794.Extension.Internal.Domains.Realizes
#print IU1794.Extension.Internal.SetFunction
#print IU1794.Extension.Internal.SetBijection
#print IU1794.Extension.Internal.SetAtMost
#print IU1794.Extension.Internal.SetInitial
#print IU1794.Extension.Internal.FullFunctions
#print IU1794.Extension.Internal.FullSubsets
#print IU1794.Extension.Internal.PresentedOrdinal
#print axioms IU1794.face_applications
#print axioms IU1794.FaceResult.omitDecoders
#print axioms IU1794.Extension.missing_face_tables_17_9_4
#print axioms IU1794.Extension.Internal.cut
#print axioms IU1794.Extension.Internal.mem_cut
#print axioms IU1794.Extension.Internal.powers
#print axioms IU1794.Extension.Internal.mem_powers
#print axioms IU1794.Extension.Internal.product
#print axioms IU1794.Extension.Internal.mem_product
#print axioms IU1794.Extension.Internal.pair_mem_product
#print axioms IU1794.Extension.Internal.functional
#print axioms IU1794.Extension.Internal.functional_congr
#print axioms IU1794.Extension.Internal.space
#print axioms IU1794.Extension.Internal.restrictGraph
#print axioms IU1794.Extension.Internal.mem_restrict
#print axioms IU1794.Extension.Internal.Maps
#print axioms IU1794.Extension.Internal.truth_space
#print axioms IU1794.Extension.Internal.PairClosed
#print axioms IU1794.Extension.Internal.pair_eq
#print axioms IU1794.Extension.Internal.ordered
#print axioms IU1794.Extension.Internal.ordered_mk
#print axioms IU1794.Extension.Internal.Edge
#print axioms IU1794.Extension.Internal.PowerOf
#print axioms IU1794.Extension.Internal.ProductOf
#print axioms IU1794.Extension.Internal.FunctionOn
#print axioms IU1794.Extension.Internal.SpaceOf
#print axioms IU1794.Extension.Internal.Laws
#print axioms IU1794.Extension.Internal.truth_product
#print axioms IU1794.Extension.Internal.laws
#print axioms IU1794.Extension.Internal.Laws.powerOf
#print axioms IU1794.Extension.Internal.Laws.productOf
#print axioms IU1794.Extension.Internal.Laws.spaceOf
#print axioms IU1794.Extension.Internal.Laws.full
#print axioms IU1794.Extension.Internal.pair_product
#print axioms IU1794.Extension.Internal.restricted
#print axioms IU1794.Extension.Internal.Laws.restrict
#print axioms IU1794.Extension.Internal.keyName
#print axioms IU1794.Extension.Internal.keys
#print axioms IU1794.Extension.Internal.same_refl
#print axioms IU1794.Extension.Internal.edge_move
#print axioms IU1794.Extension.Internal.edge_graph
#print axioms IU1794.Extension.Internal.truth_keys
#print axioms IU1794.Extension.Internal.truth_graph
#print axioms IU1794.Extension.Internal.Access
#print axioms IU1794.Extension.Internal.access
#print axioms IU1794.Extension.Internal.Access.mem
#print axioms IU1794.Extension.Internal.Maps.reads
#print axioms IU1794.Extension.Internal.Maps.eval
#print axioms IU1794.Extension.Internal.Access.maps
#print axioms IU1794.Extension.Internal.Access.graph_mem
#print axioms IU1794.Extension.Internal.Access.recover
#print axioms IU1794.Extension.Internal.Laws.maps
#print axioms IU1794.Extension.Internal.Access.clean_read
#print axioms IU1794.Extension.Internal.read_eq
#print axioms IU1794.Extension.Internal.slots
#print axioms IU1794.Extension.Internal.inputs
#print axioms IU1794.Extension.Internal.decoders
#print axioms IU1794.Extension.Internal.banks
#print axioms IU1794.Extension.Internal.trim
#print axioms IU1794.Extension.Internal.clean
#print axioms IU1794.Extension.Internal.Frame
#print axioms IU1794.Extension.Internal.frame
#print axioms IU1794.Extension.Internal.Indexing
#print axioms IU1794.Extension.Internal.indexing
#print axioms IU1794.Extension.Internal.Frame.inputOwn
#print axioms IU1794.Extension.Internal.Frame.decoderOwn
#print axioms IU1794.Extension.Internal.Frame.tuple_mem
#print axioms IU1794.Extension.Internal.Frame.asMaps
#print axioms IU1794.Extension.Internal.Frame.decoder
#print axioms IU1794.Extension.Internal.Frame.trim_mem
#print axioms IU1794.Extension.Internal.Frame.input_mem
#print axioms IU1794.Extension.Internal.Frame.input_full
#print axioms IU1794.Extension.Internal.Frame.bank_mem
#print axioms IU1794.Extension.Internal.Frame.bank_read
#print axioms IU1794.Extension.Internal.Frame.bank_value
#print axioms IU1794.Extension.Internal.sites
#print axioms IU1794.Extension.Internal.tables
#print axioms IU1794.Extension.Internal.labels
#print axioms IU1794.Extension.Internal.faceInput
#print axioms IU1794.Extension.Internal.ReadsAt
#print axioms IU1794.Extension.Internal.CompleteBank
#print axioms IU1794.Extension.Internal.Covered
#print axioms IU1794.Extension.Internal.Domains
#print axioms IU1794.Extension.Internal.domains
#print axioms IU1794.Extension.Internal.Domains.tableOwn
#print axioms IU1794.Extension.Internal.Domains.labelOwn
#print axioms IU1794.Extension.Internal.Domains.tableMaps
#print axioms IU1794.Extension.Internal.Domains.labelMaps
#print axioms IU1794.Extension.Internal.Domains.tuple_mem
#print axioms IU1794.Extension.Internal.Domains.cover_forward
#print axioms IU1794.Extension.Internal.Domains.cover_reverse
#print axioms IU1794.Extension.Internal.Domains.cover_iff
#print axioms IU1794.Extension.Internal.Domains.ordinary
#print axioms IU1794.Extension.Internal.Access.lookup
#print axioms IU1794.Extension.Internal.Domains.args
#print axioms IU1794.Extension.Internal.Domains.rules
#print axioms IU1794.Extension.Internal.Domains.outputs
#print axioms IU1794.Extension.Internal.Domains.assignments
#print axioms IU1794.Extension.Internal.Domains.lists
#print axioms IU1794.Extension.Internal.Domains.siteAt
#print axioms IU1794.Extension.Internal.Domains.faceAt
#print axioms IU1794.Extension.Internal.Domains.argAt
#print axioms IU1794.Extension.Internal.Domains.slotAt
#print axioms IU1794.Extension.Internal.Domains.Executes
#print axioms IU1794.Extension.Internal.Domains.CoversWorld
#print axioms IU1794.Extension.Internal.Domains.WorldUniversal
#print axioms IU1794.Extension.Internal.Domains.executes
#print axioms IU1794.Extension.Internal.Domains.complete_iff
#print axioms IU1794.Extension.Internal.Domains.world_iff
#print axioms IU1794.Extension.Internal.Domains.omitted
#print axioms IU1794.Extension.Internal.imageIn
#print axioms IU1794.Extension.Internal.image_truth
#print axioms IU1794.Extension.Internal.Images
#print axioms IU1794.Extension.Internal.images
#print axioms IU1794.Extension.Internal.edge_parts
#print axioms IU1794.Extension.Internal.Domains.catalogue
#print axioms IU1794.Extension.Internal.Domains.indexSet
#print axioms IU1794.Extension.Internal.Domains.catalogue_spec
#print axioms IU1794.Extension.Internal.Domains.lists_spec
#print axioms IU1794.Extension.Internal.Domains.slots_exact
#print axioms IU1794.Extension.Internal.Domains.ReadsWorld
#print axioms IU1794.Extension.Internal.Domains.FamilyCovers
#print axioms IU1794.Extension.Internal.Domains.Indexed
#print axioms IU1794.Extension.Internal.Domains.FamilyUniversal
#print axioms IU1794.Extension.Internal.Domains.family_iff
#print axioms IU1794.Extension.Internal.AtMost
#print axioms IU1794.Extension.Internal.atMost_iff
#print axioms IU1794.Extension.Internal.InitialIn
#print axioms IU1794.Extension.Internal.initialIn
#print axioms IU1794.Extension.Internal.Equinumerous
#print axioms IU1794.Extension.Internal.ordinal_mem
#print axioms IU1794.Extension.Internal.ordinal_inj
#print axioms IU1794.Extension.Internal.equinumerous_iff
#print axioms IU1794.Extension.Internal.Unordered
#print axioms IU1794.Extension.Internal.Kuratowski
#print axioms IU1794.Extension.Internal.or_truth
#print axioms IU1794.Extension.Internal.oneSet
#print axioms IU1794.Extension.Internal.twoSet
#print axioms IU1794.Extension.Internal.one_mem
#print axioms IU1794.Extension.Internal.two_truth
#print axioms IU1794.Extension.Internal.kuratowski
#print axioms IU1794.Extension.Internal.collapse
#print axioms IU1794.Extension.Internal.collapse_mem
#print axioms IU1794.Extension.Internal.collapse_eq
#print axioms IU1794.Extension.Internal.collapse_belongs
#print axioms IU1794.Extension.Internal.collapse_two
#print axioms IU1794.Extension.Internal.collapse_pair
#print axioms IU1794.Extension.Internal.universeSet
#print axioms IU1794.Extension.Internal.transitive
#print axioms IU1794.Extension.Internal.SetObj
#print axioms IU1794.Extension.Internal.pairSet
#print axioms IU1794.Extension.Internal.pairSet_congr
#print axioms IU1794.Extension.Internal.SetFunction
#print axioms IU1794.Extension.Internal.collapse_power
#print axioms IU1794.Extension.Internal.collapse_edge
#print axioms IU1794.Extension.Internal.collapse_function
#print axioms IU1794.Extension.Internal.collapse_space
#print axioms IU1794.Extension.Internal.pair_transport
#print axioms IU1794.Extension.Internal.Domains.RunsIn
#print axioms IU1794.Extension.Internal.Domains.CoversIn
#print axioms IU1794.Extension.Internal.Domains.UniversalIn
#print axioms IU1794.Extension.Internal.Domains.runs_iff
#print axioms IU1794.Extension.Internal.Domains.covers_iff
#print axioms IU1794.Extension.Internal.Domains.universal_iff
#print axioms IU1794.Extension.Internal.SetAtMost
#print axioms IU1794.Extension.Internal.SetBijection
#print axioms IU1794.Extension.Internal.SetInitial
#print axioms IU1794.Extension.Internal.inUniverse
#print axioms IU1794.Extension.Internal.setAtMost_iff
#print axioms IU1794.Extension.Internal.set_initial
#print axioms IU1794.Extension.Internal.set_bijection
#print axioms IU1794.Extension.Internal.of_set_bijection
#print axioms IU1794.Extension.Internal.check_inj
#print axioms IU1794.Extension.Internal.Access.identify
#print axioms IU1794.Extension.Internal.lengthName
#print axioms IU1794.Extension.Internal.indexName
#print axioms IU1794.Extension.Internal.slotIndex
#print axioms IU1794.Extension.Internal.Length
#print axioms IU1794.Extension.Internal.length
#print axioms IU1794.Extension.Internal.address
#print axioms IU1794.Extension.Internal.index_graph
#print axioms IU1794.Extension.Internal.index_size
#print axioms IU1794.Extension.Internal.Domains.positions
#print axioms IU1794.Extension.Internal.Domains.points
#print axioms IU1794.Extension.Internal.Domains.faces
#print axioms IU1794.Extension.Internal.Domains.axis
#print axioms IU1794.Extension.Internal.Domains.alphabet
#print axioms IU1794.Extension.Internal.Domains.reals
#print axioms IU1794.Extension.Internal.Domains.spaces
#print axioms IU1794.Extension.Internal.Domains.axis_exact
#print axioms IU1794.Extension.Internal.Domains.point_exact
#print axioms IU1794.Extension.Internal.FaceClosed
#print axioms IU1794.Extension.Internal.face_closed
#print axioms IU1794.Extension.Internal.Domains.face_exact
#print axioms IU1794.Extension.Internal.Domains.inputPoint
#print axioms IU1794.Extension.Internal.Domains.all_inputs
#print axioms IU1794.Extension.Internal.Domains.bitSet
#print axioms IU1794.Extension.Internal.Domains.Realizes
#print axioms IU1794.Extension.Internal.Domains.realize
#print axioms IU1794.Extension.Internal.link
#print axioms IU1794.Extension.Internal.along
#print axioms IU1794.Extension.Internal.joinValue
#print axioms IU1794.Extension.Internal.joined
#print axioms IU1794.Extension.Internal.joined_truth
#print axioms IU1794.Extension.Internal.Joins
#print axioms IU1794.Extension.Internal.joins
#print axioms IU1794.Extension.Internal.ordered_inj
#print axioms IU1794.Extension.Internal.Joins.rekey
#print axioms IU1794.Extension.Internal.Domains.SameRows
#print axioms IU1794.Extension.Internal.Domains.to_slots
#print axioms IU1794.Extension.Internal.Domains.from_slots
#print axioms IU1794.Extension.Internal.Domains.realize_ordinal
#print axioms IU1794.Extension.Internal.Domains.ReadsIn
#print axioms IU1794.Extension.Internal.Domains.OrdinalCovers
#print axioms IU1794.Extension.Internal.Domains.OrdinalUniversal
#print axioms IU1794.Extension.Internal.Domains.FamilyIn
#print axioms IU1794.Extension.Internal.Domains.addresses
#print axioms IU1794.Extension.Internal.Domains.rows_iff
#print axioms IU1794.Extension.Internal.Domains.ordinal_iff
#print axioms IU1794.Extension.Internal.Domains.familyIn_iff
#print axioms IU1794.Extension.Internal.FullFunctions
#print axioms IU1794.Extension.Internal.FullSubsets
#print axioms IU1794.Extension.Internal.Domains.AtLength
#print axioms IU1794.Extension.Internal.Domains.Exact
#print axioms IU1794.Extension.Internal.Domains.atLength
#print axioms IU1794.Extension.Internal.Domains.exact
#print axioms IU1794.Extension.Internal.PresentedOrdinal
#print axioms IU1794.Extension.Internal.ord_monotone
#print axioms IU1794.Extension.Internal.present
#print axioms IU1794.Extension.Internal.omega_type
#print axioms IU1794.Extension.Internal.Interpretation
#print axioms IU1794.Extension.Internal.interpretation
#print axioms IU1794.Extension.Internal.Interpretation.U
#print axioms IU1794.Extension.Internal.Interpretation.omega
#print axioms IU1794.Extension.Internal.Interpretation.K
#print axioms IU1794.Extension.Internal.Interpretation.T
#print axioms IU1794.Extension.Internal.Interpretation.Q
#print axioms IU1794.Extension.Internal.Interpretation.R
#print axioms IU1794.Extension.Internal.Interpretation.P
#print axioms IU1794.Extension.Internal.Interpretation.continuum_iff
#print axioms IU1794.Extension.Internal.Interpretation.full_sets
#print axioms IU1794.Extension.Internal.Interpretation.Realization
#print axioms IU1794.Extension.Internal.Interpretation.assemble
#print axioms IU1794.Extension.Internal.realize_all
#print axioms IU1794.Extension.Internal.any_axes
#print axioms IU1794.Extension.Internal.BooleanExtension
#print axioms IU1794.Extension.Internal.CohenExtension
#print axioms IU1794.Extension.Internal.on_boolean
#print axioms IU1794.Extension.Internal.on_cohen
#print axioms IU1794.Extension.Internal.internal_missing_face_tables_17_9_4
