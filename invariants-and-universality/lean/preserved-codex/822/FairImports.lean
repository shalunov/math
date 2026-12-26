import IU822FairWhole
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let hdr := env.header
  for (name, md) in hdr.moduleNames.zip hdr.moduleData do
    let file ← findOLean name
    IO.println <| String.intercalate "\t" ([toString name, toString file] ++
      (md.imports.toList.map fun i => toString i.module))

