import ClosedSequence1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.matrix_pieces
#print axioms IU1634.Internal.matrix_pieces
#check @IU1634.Internal.closed_section
#print axioms IU1634.Internal.closed_section
#check @IU1634.Internal.section_book_iff
#print axioms IU1634.Internal.section_book_iff
#check @IU1634.Internal.read_sections
#print axioms IU1634.Internal.read_sections
#check @IU1634.Internal.internal_fsigma
#print axioms IU1634.Internal.internal_fsigma
open Lean
run_cmd do
  let localModules := [`PieceMatrix1634, `PieceEnumeration1634, `ClosedSequence1634]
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
