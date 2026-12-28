import IU1636Windows
import Lean.Util.CollectAxioms

#print IU.Model1636.Extension.windowEntry
#print IU.Model1636.Extension.windows
#print IU.Model1636.Extension.Link
#print IU.Model1636.Extension.Test3
#print IU.Model1636.Extension.Exclusion
#print IU.Model1636.Extension.LineAt
#print IU.Model1636.Extension.TripleAt
#print IU.Model1636.Extension.PatternAt
#print IU.Model1636.Extension.AllPatterns
#print IU.Model1636.Extension.MissingPattern
#print IU.Model1636.Extension.diagAt
#print IU.Model1636.Extension.Avoid
#print IU.Model1636.Extension.Displays
#print IU.Model1636.Extension.LowerPatterns
#check @IU.Model1636.Extension.in_window
#print axioms IU.Model1636.Extension.in_window
#check @IU.Model1636.Extension.SectionName.patterns
#print axioms IU.Model1636.Extension.SectionName.patterns
#check @IU.Model1636.Extension.bitSet_at
#print axioms IU.Model1636.Extension.bitSet_at
#check @IU.Model1636.Extension.bitSet_typed
#print axioms IU.Model1636.Extension.bitSet_typed
#check @IU.Model1636.Extension.address_indices
#print axioms IU.Model1636.Extension.address_indices
#check @IU.Model1636.Extension.select_address
#print axioms IU.Model1636.Extension.select_address
#check @IU.Model1636.Extension.exclusions
#print axioms IU.Model1636.Extension.exclusions
#check @IU.Model1636.Extension.readings
#print axioms IU.Model1636.Extension.readings
#check @IU.Model1636.Extension.missing_pattern
#print axioms IU.Model1636.Extension.missing_pattern
#check @IU.Model1636.Extension.partial_smaller
#print axioms IU.Model1636.Extension.partial_smaller
#check @IU.Model1636.Extension.MissingPattern.lower
#print axioms IU.Model1636.Extension.MissingPattern.lower
#check @IU.Model1636.Extension.model_windows
#print axioms IU.Model1636.Extension.model_windows
#check @IU.Model1636.Extension.successive_windows
#print axioms IU.Model1636.Extension.successive_windows

open Lean
run_cmd do
  let names := #[`WindowPattern1636,
    `WindowLocal1636,
    `WindowReading1636,
    `WindowDiagram1636,
    `WindowBound1636,
    `WindowResize1636,
    `WindowLower1636,
    `IU1636Windows]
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
