import Lean.Replay
import Lean.Util.FoldConsts

/-!
Run with `lean --run ReplayIU923.lean Module1 Module2 --check Namespace.theorem1 ...`.
Rebuild all named modules first. Named modules are replayed together, with their
external imports as the kernel baseline. The target proofs are absent from this
baseline. Check dependencies by walking constant bodies in the replayed environment.
-/

open Lean

namespace ReplayIU923

private def loadLocal (mod : Name) : IO ModuleData := do
  let path ← findOLean mod
  let server := OLeanLevel.server.adjustFileName path
  let priv := OLeanLevel.private.adjustFileName path
  let parts ← if ← server.pathExists then
      readModuleDataParts #[path, server, priv]
    else readModuleDataParts #[path]
  let some (data, _) := parts.back? | throw <| IO.userError s!"empty module {mod}"
  unless data.isModule == (parts.size == 3) do
    throw <| IO.userError s!"incomplete or stale module parts for {mod}"
  unless data.constNames == data.constants.map ConstantInfo.name do
    throw <| IO.userError s!"malformed declaration list for {mod}"
  IO.println s!"module {mod}  file={path}  parts={parts.size}  declarations={data.constants.size}"
  return data

/-- Traverse the full kernel data, including opaque values and private proofs.
The visit set also handles cycles between inductive types and constructors. -/
private def audit (env : Kernel.Environment) (roots : List Name) : IO (Nat × Array Name) := do
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  while let name :: tail := pending do
    pending := tail
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.find? name | throw <| IO.userError s!"missing dependency {name}"
    if ci matches .axiomInfo _ then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throw <| IO.userError s!"unexpected axiom {name}"
      axioms := axioms.insert name
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then pending := dep :: pending
  return (seen.size, axioms.toArray.qsort Name.lt)

private def check (mods targets : List Name) : IO Unit := do
  initSearchPath (← findSysroot)
  IO.println s!"Lean {Lean.versionString}  kernel replay over external imports"
  let mut mirrors : Array Name := #[]
  let mut imports := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut owners : Std.HashMap Name Name := {}
  for mod in mods do
    let data ← loadLocal mod
    for imp in data.imports do
      if !mods.contains imp.module then imports := imports.push imp
    for ci in data.constants do
      -- Lean generates this executable mirror of structural recursion. It is
      -- absent from the kernel baseline and from the replay. Any dependency
      -- on it in the safe closure will therefore be a replay failure.
      if ci.name == ci.name.getPrefix.str "_unsafe_rec" && ci.isPartial then
        mirrors := mirrors.push ci.name
        IO.println s!"compiler-only mirror excluded: {ci.name}, unsafe={ci.isUnsafe}, partial={ci.isPartial}"
        continue
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"replay would skip {ci.name} in {mod}"
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"local axiom {ci.name} in {mod}"
      if let some earlier := decls[ci.name]? then
        unless earlier == ci do
          throw <| IO.userError s!"conflicting local declaration {ci.name}"
        IO.println s!"identical repeated declaration: {ci.name} from {owners[ci.name]!}, {mod}"
        continue
      decls := decls.insert ci.name ci
      owners := owners.insert ci.name mod
  for n in targets do
    unless decls[n]? matches some (.thmInfo _) do
      throw <| IO.userError s!"no theorem {n} in the selected modules"
  let base ← importModules imports {} (trustLevel := 0) (level := .private)
  for mod in mods do
    if base.header.moduleNames.contains mod then
      throw <| IO.userError s!"module already in external dependencies: {mod}"
  let kernel := base.toKernelEnv
  for (name, _) in decls do
    if (kernel.find? name).isSome then
      throw <| IO.userError s!"declaration already in external dependencies: {name}"
  unless decls.contains `IU923.run do
    throw <| IO.userError "missing kernel definition IU923.run"
  let replayed ← kernel.replay decls
  for n in mirrors do
    if (replayed.find? n).isSome || !decls.contains n.getPrefix then
      throw <| IO.userError s!"unexpected executable mirror {n}"
  for (name, ci) in decls do
    unless replayed.find? name == some ci do
      throw <| IO.userError s!"missing or changed declaration after replay: {name}"
  for n in targets do
    let (size, axs) ← audit replayed [n]
    IO.println s!"theorem {n}  module={owners[n]!}  closure={size}  axioms={axs.toList}"
  let (size, axs) ← audit replayed decls.keys
  IO.println s!"PASS  replayed={decls.size}  named={targets.length}  closure={size}  axioms={axs.toList}"

end ReplayIU923

def main (args : List String) : IO Unit := do
  let mods := (args.takeWhile (· != "--check")).map String.toName
  let targets := (args.drop (mods.length + 1)).map String.toName
  if mods.isEmpty || targets.isEmpty || (mods ++ targets).any (·.isAnonymous) then
    throw <| IO.userError "usage: lean --run ReplayIU923.lean MODULE ... --check THEOREM ..."
  ReplayIU923.check mods targets
