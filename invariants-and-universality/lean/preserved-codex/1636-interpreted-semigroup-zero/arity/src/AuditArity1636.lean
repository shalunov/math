import IU1636Arity
import Lean.Util.CollectAxioms

#print IU.Model1636.Extension.Local
#print IU.Model1636.Extension.Listed
#print IU.Model1636.Extension.Cut
#print IU.Model1636.Extension.SigmaOn
#print IU.Model1636.Extension.Cylinders
#print IU.Model1636.Extension.TupleBorel
#print IU.Model1636.Extension.TupleMap
#print IU.Model1636.Extension.Pull
#print IU.Model1636.Extension.OutputSigma
#print IU.Model1636.Extension.OutputBorel
#print IU.Model1636.Extension.TupleMeasurable
#print IU.Model1636.Extension.Relabel
#print IU.Model1636.Extension.DecodesAt
#print IU.Model1636.Extension.RepresentsAll
#print IU.Model1636.Extension.UniversalArity
#print IU.Model1636.Extension.AllArities
#print IU.Model1636.Extension.PositiveArities
#print IU.Model1636.Extension.MeasurableOperation
#print IU.Model1636.Extension.UniformOperation
#print IU.Model1636.Extension.UniformCatalogue
#check @IU.Model1636.Extension.projection
#print axioms IU.Model1636.Extension.projection
#check @IU.Model1636.Extension.Local.select
#print axioms IU.Model1636.Extension.Local.select
#check @IU.Model1636.Extension.Local.finite
#print axioms IU.Model1636.Extension.Local.finite
#check @IU.Model1636.Extension.Local.list
#print axioms IU.Model1636.Extension.Local.list
#check @IU.Model1636.Extension.Local.bits
#print axioms IU.Model1636.Extension.Local.bits
#check @IU.Model1636.Extension.borel_event
#print axioms IU.Model1636.Extension.borel_event
#check @IU.Model1636.Extension.graph_name
#print axioms IU.Model1636.Extension.graph_name
#check @IU.Model1636.Extension.operation_graph
#print axioms IU.Model1636.Extension.operation_graph
#check @IU.Model1636.Extension.tuple_set
#print axioms IU.Model1636.Extension.tuple_set
#check @IU.Model1636.Extension.factor_rows
#print axioms IU.Model1636.Extension.factor_rows
#check @IU.Model1636.Extension.arity_at
#print axioms IU.Model1636.Extension.arity_at
#check @IU.Model1636.Extension.internal_arities
#print axioms IU.Model1636.Extension.internal_arities
#check @IU.Model1636.Extension.interpreted_arities
#print axioms IU.Model1636.Extension.interpreted_arities
#check @IU.Model1636.Extension.TupleMap.measurable
#print axioms IU.Model1636.Extension.TupleMap.measurable
#check @IU.Model1636.Extension.catalogue
#print axioms IU.Model1636.Extension.catalogue
#check @IU.Model1636.Extension.RepresentsAll.smaller
#print axioms IU.Model1636.Extension.RepresentsAll.smaller
#check @IU.Model1636.Extension.MeasurableOperation.uniform
#print axioms IU.Model1636.Extension.MeasurableOperation.uniform
#check @IU.Model1636.Extension.model_catalogue
#print axioms IU.Model1636.Extension.model_catalogue
#check @IU.Model1636.Extension.successive_catalogue
#print axioms IU.Model1636.Extension.successive_catalogue

open Lean
run_cmd do
  let names := #[`ArityLocal1636,
    `ArityPredicates1636,
    `ArityLists1636,
    `AritySigma1636,
    `ArityUnions1636,
    `ArityEvents1636,
    `ArityGraph1636,
    `ArityRoster1636,
    `ArityTuples1636,
    `ArityLabels1636,
    `ArityFactor1636,
    `ArityAll1636,
    `ArityImage1636,
    `ArityMeasurable1636,
    `ArityCatalog1636,
    `ArityRel1636,
    `ArityPad1636,
    `AritySmall1636,
    `IU1636Arity]
  let env ← getEnv
  let mut files : Nat := 0
  let mut consts : Nat := 0
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless names.contains m do continue
    files := files + 1
    if d.constNames.isEmpty then throwError "Empty module {m}"
    for c in d.constNames.qsort Name.lt do
      unless env.contains c do throwError "No declaration for {c}"
      let axs ← collectAxioms c
      IO.println s!"{m}\t{c}\t{axs}"
      for a in axs do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {c}"
      consts := consts + 1
  unless files == names.size do throwError "Wrong module count {files}"
  IO.println s!"Checked {consts} declarations in {files} new modules."
