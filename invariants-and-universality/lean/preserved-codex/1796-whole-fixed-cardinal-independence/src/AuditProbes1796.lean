import PatternOmission1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000

#check IU1796.Lower.along
#print axioms IU1796.Lower.along
#check IU1796.Lower.word_map
#print axioms IU1796.Lower.word_map
#check IU1796.Lower.word_mem
#print axioms IU1796.Lower.word_mem
#check IU1796.Lower.word_unique
#print axioms IU1796.Lower.word_unique
#check IU1796.Lower.same_length
#print axioms IU1796.Lower.same_length
#check IU1796.Lower.dProbe
#print axioms IU1796.Lower.dProbe
#check IU1796.Lower.probe_table
#print axioms IU1796.Lower.probe_table
#check IU1796.Lower.quotient_probe
#print axioms IU1796.Lower.quotient_probe
#check IU1796.Lower.local_probe
#print axioms IU1796.Lower.local_probe
#check IU1796.Lower.dBook
#print axioms IU1796.Lower.dBook
#check IU1796.Lower.probe_book
#print axioms IU1796.Lower.probe_book
#check IU1796.Lower.list_probes
#print axioms IU1796.Lower.list_probes
#check IU1796.Lower.alphabet_exists
#print axioms IU1796.Lower.alphabet_exists
#check IU1796.Lower.Alphabet.unique_read
#print axioms IU1796.Lower.Alphabet.unique_read
#check IU1796.Lower.output_formula
#print axioms IU1796.Lower.output_formula
#check IU1796.Lower.alphabet_decoder
#print axioms IU1796.Lower.alphabet_decoder
#check IU1796.Lower.Alphabet.read_digit
#print axioms IU1796.Lower.Alphabet.read_digit
#check IU1796.Lower.matrix_row
#print axioms IU1796.Lower.matrix_row
#check IU1796.Lower.Alphabet.labels
#print axioms IU1796.Lower.Alphabet.labels
#check IU1796.Lower.Pattern.lift
#print axioms IU1796.Lower.Pattern.lift
#check IU1796.Lower.omit_patterns
#print axioms IU1796.Lower.omit_patterns
#check IU1796.Lower.cohen_omission
#print axioms IU1796.Lower.cohen_omission

open Lean in
run_cmd do
  let env ← getEnv
  let targets := #[`ProductRead1796, `ProbeTables1796, `ProbeBooks1796, `ListProbes1796, `LabelCodes1796, `ReadDigits1796, `ProductPatterns1796, `PatternOmission1796]
  let accept := #[`propext, `Classical.choice, `Quot.sound]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  unless env.header.trustLevel == 0 do throwError "Nonzero trust"
  logInfo m!"Trust level {env.header.trustLevel}"
  for (decl, info) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless targets.contains mod do continue
    if info.isUnsafe then throwError "Unsafe {decl}"
    let deps ← collectAxioms decl
    for ax in deps do
      unless accept.contains ax do throwError "Unexpected axiom {ax} for {decl}"
    logInfo m!"Checked {mod} {decl} {deps}"
    found := found.insert mod
    count := count + 1
  for mod in targets do
    unless found.contains mod do throwError "Missing {mod}"
  logInfo m!"Axiom audit passed on {count} new declarations across {targets.size} modules"
  for mod in env.header.moduleNames, info in env.header.moduleData do
    let deps := String.intercalate "," (info.imports.toList.map fun imp => toString imp.module)
    logInfo m!"Reachable {mod} imports {deps}"
