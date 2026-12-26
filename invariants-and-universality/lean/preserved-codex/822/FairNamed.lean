import Lean

/-!
Run from the proof directory with `./check --run FairNamed.lean`.
With no arguments the input is every IU822Fair*.lean module in the directory.
Alternatively supply all the new module names, in any order, without suffixes.
Set FAIR_OBJECTS to the fresh object directory when it differs from the
working directory. The Lean search path must resolve these files there.

Only IU822Internal is imported. Its full dependency closure is the fixed
baseline and is never passed to replay. Each new module is read as data,
then checked by Lean.Kernel.Environment.replay after its direct imports.
The final checks require four fresh theorems with their stored type and proof.
This checks compiled objects, not a source-to-object hash manifest.
-/

open Lean

namespace FairNamed

def targets : Array Name := #[
  `IU822Internal.zf_ad_fairCoin_exists,
  `IU822Internal.printed_diagonal_evaluation_8_2_2_internal_with_fair_coin,
  `IU822Internal.printed_diagonal_evaluation_8_2_2_sentence_with_fair_coin,
  `IU822Internal.Form.realize_with_law
]

def check (b : Bool) (msg : String) : IO Unit := do
  unless b do throw <| IO.userError msg

def newModule (s : String) : Bool :=
  s.startsWith "IU822Fair" && s.toList.all (fun ch => ch.isAlphanum || ch == '_')

def modules (args : List String) : IO (Array String) := do
  let mut names := args.toArray
  if names.isEmpty then
    for entry in ← (System.FilePath.mk ".").readDir do
      let file := entry.fileName
      if file.startsWith "IU822Fair" && file.endsWith ".lean" then
        names := names.push (file.dropEnd 5).toString
  check (!names.isEmpty) "no fair-coin modules provided"
  let mut seen : Std.HashSet String := {}
  for s in names do
    check (newModule s) s!"not a fresh IU822Fair module name: {s}"
    check (!seen.contains s) s!"duplicate module: {s}"
    seen := seen.insert s
  return names.qsort

/-- Read the last (most private) part, just as in LeanChecker. -/
def loadObject (dir : System.FilePath) (mod : Name) : IO ModuleData := do
  let obj ← findOLean mod
  let localObj := dir / s!"{mod}.olean"
  check (← localObj.pathExists) s!"missing object: {localObj}"
  check ((← IO.FS.realPath obj) == (← IO.FS.realPath localObj))
    s!"unexpected search-path resolution of {mod}: {obj}"
  let mut files := #[obj]
  let server := OLeanLevel.server.adjustFileName obj
  let priv := OLeanLevel.private.adjustFileName obj
  if ← server.pathExists then
    files := files.push server
    if ← priv.pathExists then files := files.push priv
  let parts ← readModuleDataParts files
  let some (data, _) := parts.back? | throw <| IO.userError s!"no data for {mod}"
  check (data.constNames.size == data.constants.size)
    s!"inconsistent constant count in {mod}"
  return data

def replayModule (ker : Kernel.Environment) (mod : Name) (data : ModuleData) :
    IO Kernel.Environment := do
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for n in data.constNames, ci in data.constants do
    check (n == ci.name) s!"wrong declaration key {n} in {mod}"
    check ((ker.find? n).isNone && !fresh.contains n)
      s!"refusing to replay pre-existing or duplicate declaration {n} in {mod}"
    check (!ci.isUnsafe && !ci.isPartial && !ci.isAxiom)
      s!"unsafe, partial, or axiomatic declaration {n} in {mod}"
    check (!ci.type.hasSorry && !(ci.value? true).any (·.hasSorry))
      s!"sorry in {n} in {mod}"
    fresh := fresh.insert n ci
  let out ← ker.replay fresh
  for ci in data.constants do
    let some checked := out.find? ci.name |
      throw <| IO.userError s!"missing after replay: {ci.name}"
    check (ci == checked) s!"kernel declaration differs for {ci.name} in {mod}"
  IO.println s!"MODULE PASS {mod} new={fresh.size}"
  return out

def audit (args : List String) : IO Unit := do
  let names ← modules args
  initSearchPath (← findSysroot)
  let dir : System.FilePath := (← IO.getEnv "FAIR_OBJECTS").getD "."
  let base ← importModules #[{module := `IU822Internal}] {} 0
  check (base.header.trustLevel == 0) "unexpected trust level"
  let mut ker := base.toKernelEnv
  for n in targets do
    check ((ker.find? n).isNone) s!"target already exists in baseline: {n}"
  IO.println s!"Lean {Lean.versionString} {Lean.githash}"
  IO.println s!"BASE IU822Internal trust=0 import-only object={← IO.FS.realPath (← findOLean `IU822Internal)}"
  IO.println s!"FAIR_OBJECTS {← IO.FS.realPath dir}"
  let mut pending : Array (Name × ModuleData) := #[]
  for s in names do
    let m := s.toName
    check ((base.getModuleIdx? m).isNone) s!"module already imported in baseline: {m}"
    pending := pending.push (m, ← loadObject dir m)
  let mut done : NameSet := {}
  let mut origins : Std.HashMap Name (Name × ConstantInfo) := {}
  let mut count := 0
  for _ in [:names.size] do
    if pending.isEmpty then break
    let mut rest := #[]
    for (m, data) in pending do
      if data.imports.all (fun imp =>
          done.contains imp.module || (base.getModuleIdx? imp.module).isSome) then
        ker ← replayModule ker m data
        done := done.insert m
        count := count + data.constants.size
        for ci in data.constants do
          if targets.contains ci.name then origins := origins.insert ci.name (m,ci)
      else
        rest := rest.push (m,data)
    if rest.size == pending.size then
      for (m,data) in rest do
        for imp in data.imports do
          if !done.contains imp.module && (base.getModuleIdx? imp.module).isNone then
            IO.eprintln s!"unresolved dependency: {m} imports {imp.module}"
      throw <| IO.userError "cyclic or incomplete input list"
    pending := rest
  check pending.isEmpty "not all modules were replayed"
  for n in targets do
    let some (m,ci) := origins[n]? |
      throw <| IO.userError s!"missing new theorem: {n}"
    let some checked := ker.find? n |
      throw <| IO.userError s!"missing target in kernel: {n}"
    check (checked.isTheorem && checked == ci && (checked.value? true).isSome)
      s!"target is not the checked theorem with its original body: {n}"
    IO.println s!"THEOREM PASS {n} module={m}"
  IO.println s!"KERNEL PASS modules={names.size} new={count} targets={targets.size} baselineReplayed=0"

end FairNamed

def main (args : List String) : IO UInt32 := do
  FairNamed.audit args
  return 0
