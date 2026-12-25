import IUEndModel1873Models
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean InvariantsUniversality.EndModel
set_option pp.universes true
set_option pp.proofs true

#print modelIso1873
#print printed1873_homogeneous_pairs_of_models_iff
#print printed1873_homogeneous_pairs_of_models_extension_iff
#print axioms printed1873_homogeneous_pairs_of_models_iff
#print axioms printed1873_homogeneous_pairs_of_models_extension_iff

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let reported := #[(``printed1873_homogeneous_pairs_of_models_iff, ``IU.Ch5.ind_test),
    (``printed1873_homogeneous_pairs_of_models_extension_iff, ``IU.Ch5.ind_test_extension)]
  let some idx := env.getModuleIdx? `IUEndModel1873Models | throwError "Missing model module"
  let data := env.header.moduleData[idx.toNat]!
  for c in data.constNames.qsort Name.lt do
    let some ci := env.checked.get.find? c | throwError "Missing kernel declaration {c}"
    if let .axiomInfo _ := ci then throwError "New axiom {c}"
    let axs ← collectAxioms c
    IO.println s!"axioms\t{c}\t{axs}"
    for ax in axs do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} for {c}"
  for (thm,lower) in reported do
    let some (.thmInfo ci) := env.checked.get.find? thm | throwError "Missing theorem {thm}"
    let refs := ci.value.getUsedConstantsAsSet
    for n in #[lower, ``IU.Ch5.standardModels, ``modelIso1873,
        ``printed1873_common_answers_homogeneous_pairs_iff] do
      unless refs.contains n do throwError "Missing direct proof reference {n} in {thm}"
      IO.println s!"proof\t{thm}\t{n}"
    for n in #[``IU.Ch5.NatIso, ``EveryPrinted1873SystemHasOneOrderedCopy] do
      unless ci.type.getUsedConstantsAsSet.contains n do throwError "Missing type reference {n}"
      IO.println s!"type\t{thm}\t{n}"
  IO.println s!"Checked {data.constNames.size} new declarations and both specializations."
