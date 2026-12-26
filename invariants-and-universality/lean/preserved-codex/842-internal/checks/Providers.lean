import Lean.Environment
open Lean

def main (args : List String) : IO Unit := do
  let [root, order] := args | throw (IO.userError "expected root and order file")
  initSearchPath (← findSysroot)
  let env ← Lean.importModules #[{module := root.toName}] {}
  let mods := env.header.moduleNames
  let mut localMods : Std.HashSet Name := {}
  for l in ← IO.FS.lines order do
    let [s,_,deps] := l.splitOn "\t" | throw (IO.userError "malformed source order")
    let m := s.toName
    if localMods.contains m then throw (IO.userError s!"duplicate {m}")
    unless mods.contains m do throw (IO.userError s!"not in closure {m}")
    let parts ← readModuleDataParts #[← findOLean m]
    let some (d,_) := parts[0]? | throw (IO.userError m.toString)
    let mut ds := #[]
    for i in d.imports do
      let x := i.module
      unless x == `Init || x == `Init.Prelude do
        unless localMods.contains x || x == `Mathlib.ModelTheory.Semantics do
          throw (IO.userError s!"unknown or late import {x} of {m}")
        ds := ds.push x.toString
    if (String.intercalate " " ds.toList) != deps then
      throw (IO.userError s!"imports of {m} are {ds}, expected {deps}")
    localMods := localMods.insert m
  for m in mods do
    IO.println s!"{m}\t{← findOLean m}"
