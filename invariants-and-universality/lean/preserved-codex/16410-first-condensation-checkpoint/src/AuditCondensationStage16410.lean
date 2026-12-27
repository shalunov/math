import CondensationStage16410

/-! Verification of the new hull and collapse declarations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option format.width 145
open IU16410.Construct.Condense

#check total_graph
#check collapse_exists
#check codes_countable
#check code_for
#check skolem_exists
#check Skolem.elementary
#check Collapse.truth
#check hull_image
#check power_hull
#check limit_reflection
#check reflected_collapse
#print HullImage
#print Collapse
#print Skolem
#print Elementary
#print NoLast
#print axioms IU16410.Construct.Condense.Rule
#print axioms IU16410.Construct.Condense.Partial
#print axioms IU16410.Construct.Condense.Value
#print axioms IU16410.Construct.Condense.value_def
#print axioms IU16410.Construct.Condense.agree_run
#print axioms IU16410.Construct.Condense.single_value
#print axioms IU16410.Construct.Condense.maximal_graph
#print axioms IU16410.Construct.Condense.enlarge
#print axioms IU16410.Construct.Condense.total_graph
#print axioms IU16410.Construct.Condense.Extensional
#print axioms IU16410.Construct.Condense.Collapse
#print axioms IU16410.Construct.Condense.collapse_exists
#print axioms IU16410.Construct.Condense.Collapse.range_iff
#print axioms IU16410.Construct.Condense.Collapse.transitive
#print axioms IU16410.Construct.Condense.Collapse.mem_iff
#print axioms IU16410.Construct.Condense.Collapse.fixes
#print axioms IU16410.Construct.Condense.Collapse.fixes_subsets
#print axioms IU16410.Construct.Condense.Collapse.ordinal_trace
#print axioms IU16410.Construct.Condense.codes
#print axioms IU16410.Construct.Condense.codes_countable
#print axioms IU16410.Construct.Condense.Ternary
#print axioms IU16410.Construct.Condense.eval2
#print axioms IU16410.Construct.Condense.eval2_bin
#print axioms IU16410.Construct.Condense.selector
#print axioms IU16410.Construct.Condense.Cons
#print axioms IU16410.Construct.Condense.Counter
#print axioms IU16410.Construct.Condense.cons_def
#print axioms IU16410.Construct.Condense.counter_def
#print axioms IU16410.Construct.Condense.Skolem
#print axioms IU16410.Construct.Condense.skolem_exists
#print axioms IU16410.Construct.Condense.read_extend
#print axioms IU16410.Construct.Condense.code_for
#print axioms IU16410.Construct.Condense.rel_support
#print axioms IU16410.Construct.Condense.Elementary
#print axioms IU16410.Construct.Condense.Skolem.finite_prefix
#print axioms IU16410.Construct.Condense.Skolem.counterexample
#print axioms IU16410.Construct.Condense.Skolem.elementary
#print axioms IU16410.Construct.Condense.Elementary.subset
#print axioms IU16410.Construct.Condense.Elementary.extensional
#print axioms IU16410.Construct.Condense.Elementary.higher
#print axioms IU16410.Construct.Condense.Collapse.truth
#print axioms IU16410.Construct.Condense.Collapse.elementary_image
#print axioms IU16410.Construct.Condense.Collapse.ordinal_iff
#print axioms IU16410.Construct.Condense.NoLast
#print axioms IU16410.Construct.Condense.HullImage
#print axioms IU16410.Construct.Condense.hull_image
#print axioms IU16410.Construct.Condense.power_hull
#print axioms IU16410.Construct.Condense.limit_reflection
#print axioms IU16410.Construct.Condense.HullImage.level_trace
#print axioms IU16410.Construct.Condense.reflected_collapse
run_cmd do
  let e ← Lean.getEnv
  let fresh := #[ `CollapseRun16410, `CollapseImage16410, `SkolemClosure16410, `SkolemTruth16410, `CollapseTruth16410, `CondensationStage16410 ]
  for m in fresh do
    unless e.header.moduleNames.contains m do throwError "missing {m}"
  for m in e.header.moduleNames, md in e.header.moduleData do
    let imports := md.imports.toList.map fun i => toString i.module
    IO.println ("IMPORT\t" ++ toString m ++ "\t" ++ String.intercalate "," imports)
    if fresh.contains m then
      for c in md.constants do
        if c.isUnsafe || c.isPartial then throwError "unsafe/partial {c.name}"
        if let .axiomInfo _ := c then throwError "postulate {c.name}"
        let ax ← Lean.collectAxioms c.name
        for a in ax do
          unless #[`propext,`Quot.sound,`Classical.choice].contains a do
            throwError "dependency {a} from {c.name}"
        IO.println ("AX\t" ++ toString m ++ "\t" ++ toString c.name ++ "\t" ++ String.intercalate "," (ax.toList.map toString))
        IO.println ("EDGES\t" ++ toString c.name ++ "\t" ++ String.intercalate "," (c.getUsedConstantsAsSet.toList.map toString))
