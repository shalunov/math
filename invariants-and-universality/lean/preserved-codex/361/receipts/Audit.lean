import IU361ActualSingleRows
import Lean.Util.CollectAxioms

open Lean
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `IU361ActualSingleRows | throwError "missing module"
  let ns := env.header.moduleData[i]!.constNames
  for n in ns do
    for ax in ← collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{n} uses {ax}"
  let heads := #[
    (`SingleRows.actual_borelStep,
      #[`InvariantsUniversality.PrimeExtension.SingleRows.expandedBorelStep]),
    (`SingleRows.actual_resampling_ideal, #[`SingleRows.resampling_ideal]),
    (`SingleRows.actual_single_rows, #[`SingleRows.category_perm_mask,
      `SingleRows.category_bits_mask, `SingleRows.probability_perm_mask,
      `SingleRows.probability_bits_mask]),
    (`SingleRows.actual_category_constant, #[`SingleRows.permutation_constant]),
    (`SingleRows.actual_probability_constant, #[`SingleRows.permutation_constant]),
    (`SingleRows.actual_category_perm_literal, #[`SingleRows.category_perm_literal])]
  for (n, deps) in heads do
    let some (.thmInfo t) := env.find? n | throwError "missing theorem {n}"
    let uses := t.value.getUsedConstantsAsSet
    for d in deps do
      unless uses.contains d do throwError "{n} missing {d}"
    unless n == `SingleRows.actual_borelStep do
      if t.type.getUsedConstantsAsSet.contains `SingleRows.BorelStep then
        throwError "{n} still mentions BorelStep"
      unless uses.contains `SingleRows.actual_borelStep do throwError "missing adapter in {n}"
  logInfo m!"{ns.size} new declarations, {heads.size} theorem bindings checked"
#print axioms SingleRows.actual_borelStep
#print axioms SingleRows.actual_resampling_ideal
#print axioms SingleRows.actual_single_rows
#print axioms SingleRows.actual_category_constant
#print axioms SingleRows.actual_probability_constant
#print axioms SingleRows.actual_category_perm_literal
