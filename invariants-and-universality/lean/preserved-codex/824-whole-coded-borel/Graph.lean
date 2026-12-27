import CodedBorel824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
open Lean
run_cmd do
  let env ← getEnv
  let hdr := env.header
  IO.println s!"TRUST\t{hdr.trustLevel}"
  for mod in hdr.moduleNames, data in hdr.moduleData do
    IO.println s!"MODULE\t{mod}\t{String.intercalate "," (data.imports.toList.map (·.module.toString))}"
  let mut q := #[``Brief824.inv_c_zf]
  let mut seen : NameSet := {} 
  for _ in [0:1000000] do
    if q.isEmpty then break
    let n := q.back!
    q := q.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "missing constant {n}"
    let some k := env.getModuleIdxFor? n | throwError "no original module {n}"
    let mod := hdr.moduleNames[k.toNat]!
    let refs := c.getUsedConstantsAsSet.toList
    for r in refs do
      if !seen.contains r then q := q.push r
    if !mod.isStr then continue
    if mod.getPrefix.isAnonymous then
      IO.println s!"DECL\t{mod}\t{n}\t{String.intercalate "," (refs.map (·.toString))}"
  unless q.isEmpty do throwError "unfinished declaration traversal"
  IO.println s!"COMPLETE\t{seen.toList.length}"
