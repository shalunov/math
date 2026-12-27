import IU224Printed

open Lean
set_option autoImplicit false
set_option maxHeartbeats 6000000

#check @Joined224.physical_matching_of_ad
#check @Joined224.matching_of_ad
#check @Joined224.printed_matching_2_2_4

run_cmd do
  let env ← getEnv
  for (n, mod) in [(``IU823FO.AD, `IU823Sem),
      (``IU222FO.Unordered, `IU222Unordered),
      (``IU222FO.support_of_ad, `IU222Printed),
      (``Joined224.physical_matching_iff, `Matching224),
      (``Joined224.physical_matching_of_ad, `IU224Printed),
      (``Joined224.matching_of_ad, `IU224Printed),
      (``Joined224.printed_matching_2_2_4, `IU224Printed)] do
    let some idx := env.getModuleIdxFor? n | throwError "No origin for {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Unexpected module for {n}"
    logInfo m!"Origin {n} in {mod}"
  for (n, deps) in [(``Joined224.physical_matching_of_ad,
        [``IU222FO.support_of_ad, ``Joined224.physical_matching_iff]),
      (``Joined224.matching_of_ad, [``Joined224.physical_matching_of_ad, ``Joined224.orbit_iff]),
      (``Joined224.printed_matching_2_2_4, [``Joined224.matching_of_ad, ``Joined224.mask_twice])] do
    let some (.thmInfo thm) := env.find? n | throwError "Missing theorem {n}"
    for dep in deps do
      unless thm.value.getUsedConstants.contains dep do
        throwError "Missing direct dependency {dep} of {n}"
    let axs ← collectAxioms n
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} of {n}"
    logInfo m!"Direct dependencies verified for {n}"

#print axioms Joined224.physical_matching_of_ad
#print axioms Joined224.matching_of_ad
#print axioms Joined224.printed_matching_2_2_4
