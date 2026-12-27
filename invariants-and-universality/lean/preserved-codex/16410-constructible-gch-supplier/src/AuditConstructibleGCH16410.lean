import ConstructibleGCH16410

/-! Public receiver, exact inputs, endpoint, and stock-axiom checks
of all new declarations, including generated constants. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 120000000
set_option format.width 155

open IU16410 Construct Readback

#print IU16410.ConZFC
#print IU16410.Consistent
#print IU16410.Sets.GCH
#check Condense.reflected_collapse
#check thin_next
#check derived_mem
#check mem_derived
#check cert_read
#check cert_class
#check inner_level
#check inner_constructible
#check literal_collapse
#check height_producer
#check GreedyOrder.coherent_order
#check constructible_wellordering
#check order_producer
#check IU16410.gch_from_constructible_bounds
#print IU16410.conZFC_to_consistent_gch

example : IU16410.ConZFC → IU16410.Consistent (fun V : IU16410.ZFCModel.{0} => V.GCH) :=
  IU16410.conZFC_to_consistent_gch

#print axioms IU16410.Construct.WOrder
#print axioms IU16410.Construct.Adequate
#print axioms IU16410.Construct.full_adequate
#print axioms IU16410.Construct.Thin.Same
#print axioms IU16410.Construct.Thin.Same.symm
#print axioms IU16410.Construct.Thin.Same.mono
#print axioms IU16410.Construct.Thin.Same.extend
#print axioms IU16410.Construct.Thin.head_mem
#print axioms IU16410.Construct.Thin.tail_exists
#print axioms IU16410.Construct.Thin.realize
#print axioms IU16410.Construct.Thin.alg_induct
#print axioms IU16410.Construct.Thin.Linked
#print axioms IU16410.Construct.Thin.term_support
#print axioms IU16410.Construct.Thin.Linked.symm
#print axioms IU16410.Construct.Thin.Linked.all_mp
#print axioms IU16410.Construct.Thin.compare_alg
#print axioms IU16410.Construct.Thin.Linked.plot_sub
#print axioms IU16410.Construct.Thin.compare_plot
#print axioms IU16410.Construct.thin_next
#print axioms IU16410.Construct.IWOrder
#print axioms IU16410.Construct.WOrder.toInner
#print axioms IU16410.Construct.GreedyOrder.IWO
#print axioms IU16410.Construct.GreedyOrder.IWO.out
#print axioms IU16410.Construct.GreedyOrder.IWO.restrict
#print axioms IU16410.Construct.GreedyOrder.Derive
#print axioms IU16410.Construct.GreedyOrder.First
#print axioms IU16410.Construct.GreedyOrder.Allowed
#print axioms IU16410.Construct.GreedyOrder.Earlier
#print axioms IU16410.Construct.GreedyOrder.Greedy
#print axioms IU16410.Construct.GreedyOrder.test_derive
#print axioms IU16410.Construct.GreedyOrder.test_allowed
#print axioms IU16410.Construct.GreedyOrder.test_greedy
#print axioms IU16410.Construct.smallSeq
#print axioms IU16410.Construct.smallSeq_iff
#print axioms IU16410.Construct.Small.set_by_test
#print axioms IU16410.Construct.Small.empty_test
#print axioms IU16410.Construct.Small.succ_test
#print axioms IU16410.Construct.Small.Closed
#print axioms IU16410.Construct.Small.closed_test
#print axioms IU16410.Construct.Small.omega_test
#print axioms IU16410.Construct.Small.map_test
#print axioms IU16410.Construct.small_inL
#print axioms IU16410.Construct.test_small
#print axioms IU16410.Construct.Small.entries
#print axioms IU16410.Construct.Small.constant
#print axioms IU16410.Construct.Small.prepend
#print axioms IU16410.Construct.small_adequate
#print axioms IU16410.Construct.IWOrder.Segment
#print axioms IU16410.Construct.IWOrder.IndexOf
#print axioms IU16410.Construct.IWOrder.segment_test
#print axioms IU16410.Construct.IWOrder.index_test
#print axioms IU16410.Construct.IWOrder.index_down
#print axioms IU16410.Construct.IWOrder.index_range
#print axioms IU16410.Construct.IWOrder.index_graph
#print axioms IU16410.Construct.IWOrder.range_ord
#print axioms IU16410.Construct.IWOrder.index_step
#print axioms IU16410.Construct.IWOrder.index_exists
#print axioms IU16410.Construct.IWOrder.ordinal_graph
#print axioms IU16410.Construct.wellorder_iso_inner
#print axioms IU16410.Construct.wellorder_iso
#print axioms IU16410.Construct.Readback.World
#print axioms IU16410.Construct.Readback.World.zero
#print axioms IU16410.Construct.Readback.World.right
#print axioms IU16410.Construct.Readback.universeL
#print axioms IU16410.Construct.Readback.truth
#print axioms IU16410.Construct.Readback.truthL
#print axioms IU16410.Construct.Readback.truthSet
#print axioms IU16410.Construct.Readback.truthFull
#print axioms IU16410.Construct.Readback.Pred
#print axioms IU16410.Construct.Readback.U
#print axioms IU16410.Construct.Readback.U.test
#print axioms IU16410.Construct.Readback.U.congr
#print axioms IU16410.Construct.Readback.U.mem
#print axioms IU16410.Construct.Readback.U.eq
#print axioms IU16410.Construct.Readback.U.imp
#print axioms IU16410.Construct.Readback.U.neg
#print axioms IU16410.Construct.Readback.U.both
#print axioms IU16410.Construct.Readback.U.either
#print axioms IU16410.Construct.Readback.U.iff
#print axioms IU16410.Construct.Readback.U.Family
#print axioms IU16410.Construct.Readback.U.every
#print axioms IU16410.Construct.Readback.U.some
#print axioms IU16410.Construct.Readback.U.allIn
#print axioms IU16410.Construct.Readback.U.exIn
#print axioms IU16410.Construct.Readback.U.sub
#print axioms IU16410.Construct.Readback.U.ord
#print axioms IU16410.Construct.GreedyOrder.least_label
#print axioms IU16410.Construct.GreedyOrder.least_argument
#print axioms IU16410.Construct.GreedyOrder.least_allowed
#print axioms IU16410.Construct.GreedyOrder.greedy_closed
#print axioms IU16410.Construct.GreedyOrder.Functional
#print axioms IU16410.Construct.GreedyOrder.unique_choice
#print axioms IU16410.Construct.GreedyOrder.greedy_congr
#print axioms IU16410.Construct.GreedyOrder.Pred
#print axioms IU16410.Construct.GreedyOrder.RunOK
#print axioms IU16410.Construct.GreedyOrder.RunOK.inside
#print axioms IU16410.Construct.GreedyOrder.Same
#print axioms IU16410.Construct.GreedyOrder.Same.symm
#print axioms IU16410.Construct.GreedyOrder.Same.lower
#print axioms IU16410.Construct.GreedyOrder.BreakAt
#print axioms IU16410.Construct.GreedyOrder.first_break
#print axioms IU16410.Construct.GreedyOrder.BreakAt.lower
#print axioms IU16410.Construct.GreedyOrder.compare_run
#print axioms IU16410.Construct.Readback.Ranked
#print axioms IU16410.Construct.Readback.Derived
#print axioms IU16410.Construct.Readback.derived_mem
#print axioms IU16410.Construct.Readback.derived_df
#print axioms IU16410.Construct.Readback.Ranked.Ready
#print axioms IU16410.Construct.Readback.Ranked.Ready.mono
#print axioms IU16410.Construct.Readback.Ranked.combine
#print axioms IU16410.Construct.Readback.Ranked.add
#print axioms IU16410.Construct.Readback.Ranked.start
#print axioms IU16410.Construct.Readback.Ranked.output
#print axioms IU16410.Construct.Readback.mem_derived
#print axioms IU16410.Construct.GreedyOrder.test_run
#print axioms IU16410.Construct.GreedyOrder.pair_bound
#print axioms IU16410.Construct.GreedyOrder.AllRuns
#print axioms IU16410.Construct.GreedyOrder.union_exists
#print axioms IU16410.Construct.GreedyOrder.AllRuns.subset
#print axioms IU16410.Construct.GreedyOrder.AllRuns.lower
#print axioms IU16410.Construct.GreedyOrder.AllRuns.wo
#print axioms IU16410.Construct.GreedyOrder.AllRuns.run
#print axioms IU16410.Construct.Readback.World.ext
#print axioms IU16410.Construct.Readback.World.ordParts
#print axioms IU16410.Construct.Readback.U.zero
#print axioms IU16410.Construct.Readback.U.pair
#print axioms IU16410.Construct.Readback.U.ordered
#print axioms IU16410.Construct.Readback.U.atp
#print axioms IU16410.Construct.Readback.U.allAt
#print axioms IU16410.Construct.Readback.U.exAt
#print axioms IU16410.Construct.Readback.U.succ
#print axioms IU16410.Construct.Readback.U.indset
#print axioms IU16410.Construct.Readback.U.omega
#print axioms IU16410.Construct.Readback.U.natMem
#print axioms IU16410.Construct.Readback.U.allNat
#print axioms IU16410.Construct.Readback.U.exNat
#print axioms IU16410.Construct.Readback.World.partIn
#print axioms IU16410.Construct.Readback.World.evIn
#print axioms IU16410.Construct.Readback.World.valIn
#print axioms IU16410.Construct.Readback.U.projection
#print axioms IU16410.Construct.Readback.U.atUnique
#print axioms IU16410.Construct.Readback.U.ev
#print axioms IU16410.Construct.Readback.U.valG
#print axioms IU16410.Construct.Readback.U.shiftG
#print axioms IU16410.Construct.OrderBound.pair
#print axioms IU16410.Construct.OrderBound.expand
#print axioms IU16410.Construct.OrderBound.seq_mono
#print axioms IU16410.Construct.order_bound
#print axioms IU16410.Construct.GreedyOrder.Rule
#print axioms IU16410.Construct.GreedyOrder.Coded
#print axioms IU16410.Construct.GreedyOrder.code_test
#print axioms IU16410.Construct.GreedyOrder.code_uniq
#print axioms IU16410.Construct.GreedyOrder.code_exists
#print axioms IU16410.Construct.GreedyOrder.Entry
#print axioms IU16410.Construct.GreedyOrder.table
#print axioms IU16410.Construct.GreedyOrder.adjoin_point
#print axioms IU16410.Construct.GreedyOrder.adjoin_order
#print axioms IU16410.Construct.GreedyOrder.adjoin_iwo
#print axioms IU16410.Construct.GreedyOrder.RunOK.extend
#print axioms IU16410.Construct.Readback.U.zeroVal
#print axioms IU16410.Construct.Readback.U.valRel
#print axioms IU16410.Construct.Readback.U.mAtom
#print axioms IU16410.Construct.Readback.U.mImp
#print axioms IU16410.Construct.Readback.U.mQuant
#print axioms IU16410.Construct.Readback.U.setGraph
#print axioms IU16410.Construct.Readback.U.atomG
#print axioms IU16410.Construct.Readback.U.impG
#print axioms IU16410.Construct.Readback.U.quantG
#print axioms IU16410.Construct.Readback.atom_inL
#print axioms IU16410.Construct.Readback.imp_inL
#print axioms IU16410.Construct.Readback.quant_inL
#print axioms IU16410.Construct.Readback.U.seqMem
#print axioms IU16410.Construct.Readback.U.atZero
#print axioms IU16410.Construct.Readback.U.adequate
#print axioms IU16410.Construct.Readback.U.taggedVar
#print axioms IU16410.Construct.Readback.U.taggedPar
#print axioms IU16410.Construct.Readback.U.termMem
#print axioms IU16410.Construct.Readback.U.termsG
#print axioms IU16410.Construct.Readback.terms_inL
#print axioms IU16410.Construct.Readback.U.mPlot
#print axioms IU16410.Construct.Readback.U.plotG
#print axioms IU16410.Construct.Readback.plot_inL
#print axioms IU16410.Construct.Readback.RankedOn
#print axioms IU16410.Construct.Readback.Derives
#print axioms IU16410.Construct.Readback.Built
#print axioms IU16410.Construct.Readback.U.ranked
#print axioms IU16410.Construct.Readback.U.derives
#print axioms IU16410.Construct.Readback.U.built
#print axioms IU16410.Construct.Readback.generated
#print axioms IU16410.Construct.Readback.alg_inL
#print axioms IU16410.Construct.Readback.built_class
#print axioms IU16410.Construct.Readback.built_eq
#print axioms IU16410.Construct.GreedyOrder.Literal
#print axioms IU16410.Construct.GreedyOrder.ExactTable
#print axioms IU16410.Construct.GreedyOrder.test_entry
#print axioms IU16410.Construct.GreedyOrder.exact_table
#print axioms IU16410.Construct.GreedyOrder.ExactTable.functional
#print axioms IU16410.Construct.GreedyOrder.Covers
#print axioms IU16410.Construct.GreedyOrder.AllRuns.covers
#print axioms IU16410.Construct.GreedyOrder.Search
#print axioms IU16410.Construct.GreedyOrder.test_search
#print axioms IU16410.Construct.Readback.Plots
#print axioms IU16410.Construct.Readback.StepCert
#print axioms IU16410.Construct.Readback.U.plots
#print axioms IU16410.Construct.Readback.U.stepCert
#print axioms IU16410.Construct.Readback.step_read
#print axioms IU16410.Construct.Readback.step_class
#print axioms IU16410.Construct.Readback.next_class
#print axioms IU16410.Construct.GreedyOrder.labels
#print axioms IU16410.Construct.GreedyOrder.label_iff
#print axioms IU16410.Construct.GreedyOrder.label_ord
#print axioms IU16410.Construct.GreedyOrder.search_exists
#print axioms IU16410.Construct.GreedyOrder.Search.spec
#print axioms IU16410.Construct.GreedyOrder.Search.same
#print axioms IU16410.Construct.GreedyOrder.Local
#print axioms IU16410.Construct.GreedyOrder.local_test
#print axioms IU16410.Construct.GreedyOrder.local_order
#print axioms IU16410.Construct.Readback.Entry
#print axioms IU16410.Construct.Readback.RowCert
#print axioms IU16410.Construct.Readback.Cert
#print axioms IU16410.Construct.Readback.U.entry
#print axioms IU16410.Construct.Readback.U.rowCert
#print axioms IU16410.Construct.Readback.U.cert
#print axioms IU16410.Construct.Readback.entry_eq
#print axioms IU16410.Construct.Readback.row_eq
#print axioms IU16410.Construct.Readback.cert_read
#print axioms IU16410.Construct.Readback.row_class
#print axioms IU16410.Construct.Readback.cert_step
#print axioms IU16410.Construct.Readback.cert_df
#print axioms IU16410.Construct.Readback.cert_class
#print axioms IU16410.Construct.Readback.cert_class_iff
#print axioms IU16410.Construct.test_litL
#print axioms IU16410.Construct.GreedyOrder.Op
#print axioms IU16410.Construct.GreedyOrder.atOp
#print axioms IU16410.Construct.GreedyOrder.imOp
#print axioms IU16410.Construct.GreedyOrder.quOp
#print axioms IU16410.Construct.GreedyOrder.pairRule
#print axioms IU16410.Construct.GreedyOrder.plotRule
#print axioms IU16410.Construct.GreedyOrder.binary
#print axioms IU16410.Construct.GreedyOrder.grammar
#print axioms IU16410.Construct.GreedyOrder.Covers.pair
#print axioms IU16410.Construct.GreedyOrder.Covers.binary
#print axioms IU16410.Construct.GreedyOrder.Covers.plot
#print axioms IU16410.Construct.Readback.class_full
#print axioms IU16410.Construct.Readback.inner_level
#print axioms IU16410.Construct.Readback.inner_constructible
#print axioms IU16410.Construct.GreedyOrder.Covers.cylinders
#print axioms IU16410.Construct.GreedyOrder.complete_search
#print axioms IU16410.Construct.GreedyOrder.literal_order
#print axioms IU16410.Construct.IWOrder.on_subset
#print axioms IU16410.Construct.wellorder_level
#print axioms IU16410.Construct.stage_choice
#print axioms IU16410.Construct.Readback.UniverseTrace
#print axioms IU16410.Construct.Readback.trace_formula
#print axioms IU16410.Construct.Readback.trace_class
#print axioms IU16410.Construct.Readback.trace_level
#print axioms IU16410.Construct.Readback.literal_collapse
#print axioms IU16410.Construct.Readback.subset_height
#print axioms IU16410.Construct.Readback.height_producer
#print axioms IU16410.Construct.IWOrder.absolute
#print axioms IU16410.Construct.absolute_wellorder_level
#print axioms IU16410.Construct.GreedyOrder.Birth
#print axioms IU16410.Construct.GreedyOrder.Priority
#print axioms IU16410.Construct.GreedyOrder.Birth.exists_rank
#print axioms IU16410.Construct.GreedyOrder.Birth.unique
#print axioms IU16410.Construct.GreedyOrder.Birth.occurs_test
#print axioms IU16410.Construct.GreedyOrder.Birth.test
#print axioms IU16410.Construct.GreedyOrder.Priority.test
#print axioms IU16410.Construct.GreedyOrder.Priority.compare
#print axioms IU16410.Construct.GreedyOrder.Priority.irrefl
#print axioms IU16410.Construct.GreedyOrder.Priority.trans
#print axioms IU16410.Construct.GreedyOrder.Priority.total
#print axioms IU16410.Construct.GreedyOrder.Priority.minimum
#print axioms IU16410.Construct.GreedyOrder.coherent_order
#print axioms IU16410.Construct.constructible_wellordering
#print axioms IU16410.Construct.order_producer
#print axioms IU16410.conZFC_to_consistent_gch
run_cmd do
  let e ← Lean.getEnv
  let fresh := #[ `OrderBase16410, `ThinSeq16410, `OrderBaseInner16410, `GreedyBase16410, `SmallSeq16410, `OrderIso16410, `Absolute16410, `GreedyNext16410, `GreedyCompare16410, `RankedAlg16410, `GreedyUnion16410, `AbsoluteGraphs16410, `AbsoluteValues16410, `OrderBound16410, `GreedyCode16410, `GreedyExtend16410, `AbsoluteCyl16410, `AbsoluteSeq16410, `AbsoluteOps16410, `AbsoluteAlg16410, `GreedyGraph16410, `LiteralSuccessor16410, `GreedySelect16410, `LevelWitness16410, `LiteralLevel16410, `GreedyRules16410, `InnerReadback16410, `GreedyLevels16410, `GreedyStage16410, `LiteralCollapse16410, `GreedyAbsoluteness16410, `GreedyBirth16410, `GreedyChoice16410, `ConstructibleGCH16410 ]
  for m in fresh do
    unless e.header.moduleNames.contains m do throwError "missing {m}"
  for m in e.header.moduleNames, md in e.header.moduleData do
    let imports := md.imports.toList.map fun i => toString i.module
    IO.println ("IMPORT\\t" ++ toString m ++ "\\t" ++ String.intercalate "," imports)
    if fresh.contains m then
      for c in md.constants do
        if c.isUnsafe || c.isPartial then IO.println ("GENERATED\t" ++ toString m ++ "\t" ++ toString c.name)
        if let .axiomInfo _ := c then throwError "postulate {c.name}"
        let ax ← Lean.collectAxioms c.name
        for a in ax do
          unless #[`propext,`Quot.sound,`Classical.choice].contains a do
            throwError "dependency {a} from {c.name}"
        IO.println ("AX\\t" ++ toString m ++ "\\t" ++ toString c.name ++ "\\t" ++ String.intercalate "," (ax.toList.map toString))
        IO.println ("EDGES\\t" ++ toString c.name ++ "\\t" ++ String.intercalate "," (c.getUsedConstantsAsSet.toList.map toString))

  let mut pending := [`IU16410.conZFC_to_consistent_gch]
  let mut seen : Lean.NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    let some info := e.find? name | throwError "missing constant {name}"
    if info.isUnsafe || info.isPartial then throwError "unsafe/partial in proof {name}"
    let some idx := e.getModuleIdxFor? name | throwError "missing module for {name}"
    let md := e.header.moduleNames[idx.toNat]!
    let children := info.getUsedConstantsAsSet.toList
    IO.println ("REACH\t" ++ toString md ++ "\t" ++ toString name ++ "\t" ++ String.intercalate "," (children.map toString))
    pending := children ++ pending
