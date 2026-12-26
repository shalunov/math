import IU822FairWhole
open Lean

/-- Collect transitive axioms and the immediate project dependencies of
each added declaration. The retained environment is read only. -/
def fairAudit : CoreM Unit := do
  let env ← getEnv
  let hdr := env.header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (mod, data) in hdr.moduleNames.zip hdr.moduleData do
    if mod.toString.startsWith "IU822Fair" then
      for ci in data.constants do
        let n := ci.name
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do
          throwError "Unexpected axiom dependency {n} {axs}"
        let mut used := ci.type.getUsedConstants
        if let some body := ci.value? true then
          used := used ++ body.getUsedConstants
        let project := (used.toList.filter (fun x =>
          x.toString.startsWith "IU822Internal")).eraseDups
        IO.println <| String.intercalate "\t" [mod.toString,n.toString,
          String.intercalate "," (axs.toList.map toString),
          String.intercalate "," (project.map toString)]
        count := count + 1
  unless count == 361 do throwError "Unexpected delta size {count}"

#eval fairAudit

