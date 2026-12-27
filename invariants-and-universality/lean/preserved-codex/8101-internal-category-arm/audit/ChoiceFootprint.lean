import Lean
import IU8101CategoryDetection

open Lean
set_option maxHeartbeats 24000000
run_cmd do
  let env ← getEnv
  unless env.header.trustLevel == 0 do throwError "Nonzero trust level"
  for root in [``IU8101.FO.sectionAt_ku, ``IU8101.FO.Category.continue_prefix,
      ``IU8101.FO.Category.category_positive, ``IU8101.FO.Category.category_negative,
      ``IU8101.FO.Category.category_finite_detection] do
    let mut pending := [root]
    let mut seen : NameSet := {}
    for _ in [:1000000] do
      let n :: rest := pending | break
      pending := rest
      if seen.contains n then continue
      if n == ``IU8111.DC || n == ``IU8111.dc_choice || n == ``IU8111DC.LN.lusin_novikov then
        throwError "Unrestricted DC dependency {n}"
      let some v := env.find? n | throwError "Unresolved dependency {n}"
      seen := seen.insert n
      pending := v.getUsedConstantsAsSet.toList ++ pending
    unless pending.isEmpty do throwError "Budget exceeded"
    let ad := seen.contains ``IU8111.ad_choice
    let ac := seen.contains ``IU821FO.real_choice
    if root == ``IU8101.FO.Category.category_finite_detection && !(ad && ac) then
      throwError "Missing AD specialization or real choice"
    IO.println s!"PASS {root} {seen.toList.length} reachable declarations, unrestricted DC absent, IU8111.ad_choice={ad}, IU821FO.real_choice={ac}"
