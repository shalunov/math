import CohenBorel1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.gates_unique
#print axioms IU1634.Internal.gates_unique
#check @IU1634.Internal.circuit_persists
#print axioms IU1634.Internal.circuit_persists
#check @IU1634.Internal.no_circuit
#print axioms IU1634.Internal.no_circuit
#check @IU1634.Internal.circuit_from_decoder
#print axioms IU1634.Internal.circuit_from_decoder
#check @IU1634.Internal.comparison_continuum
#print axioms IU1634.Internal.comparison_continuum
#check @IU1634.Internal.cohen_borel
#print axioms IU1634.Internal.cohen_borel
open Lean
run_cmd do
  let localModules := [`BorelLaw1634, `CircuitTruth1634, `NoCircuit1634, `CircuitLabels1634, `CohenBorel1634]
  let env ← getEnv
  for source in localModules do
    let some idx := env.header.moduleNames.idxOf? source
      | throwError "Missing module {source}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty module {source}"
    for decl in names.qsort Name.lt do
      let used ← collectAxioms decl
      for ax in used do
        unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
          throwError "Unexpected dependency {ax} in {decl}"
      IO.println s!"verified\t{source}\t{decl}\t{used}"
