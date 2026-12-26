import LMSW561634
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#check @IU1635.uni_locked_block_complete
#check @IU1634.FaceRead.ready_at_graph
#check @IU1634.FaceRead.join_at
#check @IU.Model1636.Steps.continue_graph
#check @IU1634.Finish.restrict_pair
#check @IU1634.Finish.inclusion_injective
#check @IU1634.Finish.from_data
#check @IU1634.Finish.at_graph
#check @IU1634.Finish.round_trip
#check @IU1634.Finish.square_reflect
#check @IU1634.Finish.ordinary_borel
#check @IU1634.Finish.every_decoder
#check @IU1634.Finish.ordinary_square
#check @IU1634.Finish.graph_ordinary
#check @IU1634.Finish.ordinary_bits
#check @IU1634.Finish.ordinary_arithmetic
#check @IU1634.Finish.ordinary_none
#check @IU1634.Finish.ordinary_exclusion
#check @IU1634.Finish.ordinary_positive
#check @IU1634.Finish.ordinary_four
#check @IU1634.Finish.ordinary_model
#check @IU1634.Finish.lmsw56_forcing

#print IU1634.FaceRead.GCH₀
#print IU1634.FaceRead.CompositeInput
#print IU.Model1636.Steps.ModelData
#print IU.Model1636.Steps.NamedDecoder
#print IU1634.Finish.inclusion
#print IU1634.Finish.FunctionAt
#print IU1634.Finish.HostAt
#print IU1634.Finish.graphBits
#print IU1634.Finish.ReceivesAll
#print IU1634.Finish.FourOutcome
#print IU1634.Finish.PlainOutcome
#print IU1634.Finish.CohenOutcome
#print IU1634.Finish.PositiveOutcome
#print IU1634.FaceRead.M3Result
#print IU1634.FaceRead.PlainResult
#print IU1634.FaceRead.GraphResult
#print IU1634.FaceRead.FinalComparison
#print IU1634.FaceRead.Positive
#print IU1634.FaceRead.Display

#print axioms IU1631.exactTransfer
#print axioms IU1635.uni_locked_block_complete
#print axioms IU1634.FaceRead.ready_at_graph
#print axioms IU1634.FaceRead.join_at
#print axioms IU.Model1636.Steps.continue_graph
#print axioms IU1634.Finish.at_graph
#print axioms IU1634.Finish.round_trip
#print axioms IU1634.Finish.ordinary_exclusion
#print axioms IU1634.Finish.ordinary_square
#print axioms IU1634.Finish.ordinary_model
#print axioms IU1634.Finish.lmsw56_forcing

open Lean
run_cmd do
  let localModules := [`PairAdapter1634, `GuestGraphs1634, `NamedHosts1634, `OrdinaryCodes1634,
    `OrdinarySquare1634, `OrdinaryGuests1634, `LMSW561634]
  let env ← getEnv
  let mut total := 0
  for source in localModules do
    let some ix := env.header.moduleNames.idxOf? source
      | throwError "Missing {source}"
    let data := env.header.moduleData[ix]!
    let before := total
    for decl in data.constNames.qsort Name.lt do
      let used ← collectAxioms decl
      for ax in used do
        unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
          throwError "Unexpected dependency {ax} in {decl}"
      IO.println s!"verified\t{source}\t{decl}\t{used}"
      total := total + 1
    if total == before then throwError "No declarations audited for {source}"
  IO.println s!"Audited {total} declarations across {localModules.length} modules"
