import SelectorReadout1796

#print IU1794.Extension.Model
#print IU1794.Extension.Conclusion
#print IU1796.Extended
#print IU1796.Presentation
#print IU1796.Completes
#print IU1796.Law
#print IU1796.Groups.StreamExclusion
#print IU179.Ordinary1795
#print IU179.FaceNumbers
#print FixedCardinal.Negative
#print FixedCardinal.ExactLists
#print FixedCardinal.Positive
#print IU1796.Selector.At
#print IU1796.Selector.Code
#print IU1796.Selector.SelectedRows
#print IU1796.Selector.Form
#print IU1796.Selector.Presented
#print IU1796.Selector.Receives
#print IU1796.Selector.Host
#print IU1796.Selector.FieldGraphs
#print IU1796.Selector.NamedRelation
#print IU1796.Selector.AlgebraNames
#print IU1796.Selector.Reduced
#print IU1796.Selector.OrdinaryFamilies
#print IU1796.Selector.RealizedFamily
#print IU1796.Selector.CommonField
#print IU1796.Selector.JointSelectors
#check IU179.ordinary1795
#print axioms IU179.ordinary1795
#check IU1796.interpreted_presentations_17_9_6
#print axioms IU1796.interpreted_presentations_17_9_6
#check FixedCardinal.SectionHost.ground_and_named
#print axioms FixedCardinal.SectionHost.ground_and_named
#check ClarksonHost.exists_real_banach_host
#print axioms ClarksonHost.exists_real_banach_host
#check IU1796.Selector.closed
#print axioms IU1796.Selector.closed
#check IU1796.Selector.evaluator
#print axioms IU1796.Selector.evaluator
#check IU1796.Selector.arithmetic
#print axioms IU1796.Selector.arithmetic
#check IU1796.Selector.accepted_iff
#print axioms IU1796.Selector.accepted_iff
#check IU1796.Selector.selected
#print axioms IU1796.Selector.selected
#check IU1796.Selector.quotient_row
#print axioms IU1796.Selector.quotient_row
#check IU1796.Selector.present
#print axioms IU1796.Selector.present
#check IU1796.Selector.measured
#print axioms IU1796.Selector.measured
#check IU1796.Selector.normalize
#print axioms IU1796.Selector.normalize
#check IU1796.Selector.graph_iff
#print axioms IU1796.Selector.graph_iff
#check IU1796.Selector.named_isometry
#print axioms IU1796.Selector.named_isometry
#check IU1796.Selector.host_family
#print axioms IU1796.Selector.host_family
#check IU1796.Selector.realize_relation
#print axioms IU1796.Selector.realize_relation
#check IU1796.Selector.field_graphs
#print axioms IU1796.Selector.field_graphs
#check IU1796.Selector.reduce
#print axioms IU1796.Selector.reduce
#check IU1796.Selector.ordinary_families
#print axioms IU1796.Selector.ordinary_families
#check IU1796.Selector.four_read
#print axioms IU1796.Selector.four_read
#check IU1796.Selector.read_limit
#print axioms IU1796.Selector.read_limit
#check IU1796.Selector.algebra_names
#print axioms IU1796.Selector.algebra_names
#check IU1796.Selector.realized
#print axioms IU1796.Selector.realized
#check IU1796.Selector.same_field
#print axioms IU1796.Selector.same_field
#check IU1796.Selector.joint_selectors
#print axioms IU1796.Selector.joint_selectors
#check IU1796.Selector.selectors_17_9_6
#print axioms IU1796.Selector.selectors_17_9_6

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mods := #[`ActionGraph1796, `AlgebraNames1796, `ChangeLabels1796, `CheckSeminorm1796, `Closeness1796, `CutRelations1796, `FreeLabels1796, `NamedIsometries1796, `NormCuts1796, `OrdinarySelectors1796, `PowerGraphs1796, `PowerRows1796, `QuotientRows1796, `SelectorReadout1796, `SpaceSelector1796, `WordEvaluation1796, `WordLimits1796, `FaceComparison1795, `BitTables1795, `HostComparison1795, `OrdinaryOmission1795, `Assembly1795]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  for (decl,_) in env.constants do
    let some mid := env.getModuleIdxFor? decl | continue
    let mn := env.header.moduleNames[mid.toNat]!
    if mods.contains mn then
      found := found.insert mn
      count := count + 1
      for ax in ← collectAxioms decl do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"
  for mn in mods do
    unless found.contains mn do throwError "Missing module {mn}"
  logInfo m!"Standard axiom audit passed on {count} declarations across all {mods.size} new proof modules."

open Lean in
run_cmd do
  let env ← getEnv
  for mn in env.header.moduleNames do
    logInfo m!"Reachable module {mn}"
