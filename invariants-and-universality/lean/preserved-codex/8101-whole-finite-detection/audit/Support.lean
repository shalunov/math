import Lean
import IU8101Printed

open Lean
set_option maxHeartbeats 24000000
run_cmd do
  let env ← getEnv
  let root := ``IU8101.FO.printed_finite_detection_8_10_1
  unless env.header.trustLevel == 0 do throwError "Nonzero trust"
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let some info := env.find? root | throwError "Missing endpoint"
  if info.isUnsafe then throwError "Unsafe declaration"
  let axes ← collectAxioms root
  unless axes.all (allowed.contains ·) do throwError "Additional axioms {axes}"
  IO.println s!"axioms\t{root}\t{axes}"
  let mut pending := [root]
  let mut seen : NameSet := {}
  for _ in [:1000000] do
    let n :: rest := pending | break
    pending := rest
    if seen.contains n then continue
    let some v := env.find? n | throwError "Unresolved declaration {n}"
    seen := seen.insert n
    pending := v.getUsedConstantsAsSet.toList ++ pending
  unless pending.isEmpty do throwError "Dependency traversal incomplete"
  IO.println s!"reachable\t{seen.toList.length}"
  for n in [``IU8111.DC, ``IU8111.dc_choice, ``IU8111DC.LN.lusin_novikov,
            ``IU8111.ad_choice, ``IU821FO.real_choice, ``IU8101.FO.Part,
            ``IU8101.FO.Q, ``IU8101.FO.q, ``IU8101.FO.piChart,
            ``IU8101.FO.initial, ``IU8101.FO.rest, ``IU8101.FO.CBER,
            ``IU823FO.AD, ``IU823FO.Model] do
    IO.println s!"reachable\t{n}\t{seen.contains n}"
#print axioms IU8101.FO.printed_finite_detection_8_10_1
