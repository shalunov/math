import IU1636Charts
import Lean.Util.CollectAxioms

#print IU.Model1636.Extension.BitIndex
#print IU.Model1636.Extension.Interleaves
#print IU.Model1636.Extension.Readable
#print IU.Model1636.Extension.Presentation
#print IU.Model1636.Extension.CantorMap
#print IU.Model1636.Extension.Converted
#print IU.Model1636.Extension.ChartData
#print IU.Model1636.Extension.TableAt
#print IU.Model1636.Extension.LabelsAt
#print IU.Model1636.Extension.ChartFamily
#print IU.Model1636.Extension.FactorsTogether
#print IU.Model1636.Extension.ChartedTables
#check @IU.Model1636.Extension.finite_numbering
#print axioms IU.Model1636.Extension.finite_numbering
#check @IU.Model1636.Extension.infinite_numbering
#print axioms IU.Model1636.Extension.infinite_numbering
#check @IU.Model1636.Extension.chart_bijection
#print axioms IU.Model1636.Extension.chart_bijection
#check @IU.Model1636.Extension.forward_chart
#print axioms IU.Model1636.Extension.forward_chart
#check @IU.Model1636.Extension.backward_chart
#print axioms IU.Model1636.Extension.backward_chart
#check @IU.Model1636.Extension.presentation
#print axioms IU.Model1636.Extension.presentation
#check @IU.Model1636.Extension.Presentation.conjugate
#print axioms IU.Model1636.Extension.Presentation.conjugate
#check @IU.Model1636.Extension.Local.choose_graph
#print axioms IU.Model1636.Extension.Local.choose_graph
#check @IU.Model1636.Extension.internal_charts
#print axioms IU.Model1636.Extension.internal_charts
#check @IU.Model1636.Extension.internal_labels
#print axioms IU.Model1636.Extension.internal_labels
#check @IU.Model1636.Extension.charted_tables
#print axioms IU.Model1636.Extension.charted_tables
#check @IU.Model1636.Extension.model_charts
#print axioms IU.Model1636.Extension.model_charts
#check @IU.Model1636.Extension.successive_charts
#print axioms IU.Model1636.Extension.successive_charts

open Lean
run_cmd do
  let names := #[`ChartIndex1636,
    `ChartBits1636,
    `ChartGraph1636,
    `ChartTransport1636,
    `ChartChoice1636,
    `ChartLocal1636,
    `ChartFamilies1636,
    `IU1636Charts]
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
