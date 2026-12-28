import TailBook1634
import TailPages1634
import TailSquare1634
import TailTransfer1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Tail.book
#print axioms IU1634.Native.Tail.book
#check @IU1634.Native.Tail.Book.pages
#print axioms IU1634.Native.Tail.Book.pages
#check @IU1634.Native.Tail.Book.transfer
#print axioms IU1634.Native.Tail.Book.transfer
#check @IU1634.Native.Tail.upper
#print axioms IU1634.Native.Tail.upper
#check @IU1634.Native.Tail.arithmetic
#print axioms IU1634.Native.Tail.arithmetic
open Lean
run_cmd do
  let localModules := [`TailBook1634, `TailPages1634, `TailSquare1634, `TailTransfer1634]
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

