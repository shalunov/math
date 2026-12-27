import Lean
import Lean.Replay
open Lean
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

def main (args : List String) : IO Unit := do
  let [stock,project] := args | throw (IO.userError "Pass the stock and project lists")
  initSearchPath (← findSysroot)
  let selected := (← IO.FS.lines "selected").map String.toName
  let roots ← IO.FS.lines stock
  let wanted := (← IO.FS.lines project).map String.toName
  let base ← importModules (roots.map (fun n => {module := n.toName})) {} 0
  let src ← importModules (wanted.map (fun n => {module := n})) {} 0
  let mut k := base.toKernelEnv
  for n in selected do
    if (k.find? n).isSome then throw (IO.userError s!"unexpected stock constant {n}")
  let mut total := 0
  let mut mods := 0
  let mut thms := 0
  let mut skipped := 0
  for h : i in [:src.header.moduleNames.size] do
    let mod := src.header.moduleNames[i]
    if !wanted.contains mod && !base.header.moduleNames.contains mod then
      throw (IO.userError s!"unlisted dependency {mod}")
    if wanted.contains mod then
      let mut batch : Std.HashMap Name ConstantInfo := {}
      for c in src.header.moduleData[i]!.constants do
        if c.isUnsafe || c.isPartial then
          let .defnInfo _ := c | throw (IO.userError s!"non-total nondefinition {c.name}")
          unless c.name.toString.endsWith "._unsafe_rec" do throw (IO.userError s!"unexpected helper {c.name}")
          IO.println s!"Generated helper excluded by Lean.Replay {mod} {c.name}"
          skipped := skipped + 1
          continue
        if let .axiomInfo _ := c then throw (IO.userError s!"axiom {c.name}")
        if let .thmInfo _ := c then thms := thms + 1
        batch := batch.insert c.name c
      k ← k.replay batch
      for (n,_) in batch.toList do
        if (k.find? n).isNone then throw (IO.userError s!"missing {n}")
      total := total + batch.size
      mods := mods + 1
      IO.println s!"OK {mod} {batch.size}"
  unless mods == wanted.size do throw (IO.userError s!"replayed {mods} of {wanted.size}")
  for n in selected do
    let some ci := k.find? n | throw (IO.userError s!"missing declaration {n}")
    unless ci.isTheorem || ci.isDefinition do throw (IO.userError s!"not theorem or definition {n}")
    IO.println s!"KERNEL OK {n}"
  IO.println s!"OK {mods} project modules, {total} declarations, {thms} theorems. No project axioms. Generated recursion helpers excluded {skipped}."
