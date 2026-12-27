import IU1772CoverageProduct
import Lean.Util.CollectAxioms
import Lean.Elab.Command

set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option warningAsError true
set_option Elab.async false
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods ← IO.FS.lines "order"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  let mut thms := 0
  for mod in mods do
    let some idx := env.getModuleIdx? mod.toName | throwError "module missing {mod}"
    let mut count := 0
    let mut theorems := 0
    let some md := env.header.moduleData[idx]? | throwError "data missing {mod}"
    for n in md.constNames do
      let some ci := env.find? n | throwError "declaration missing {n}"
      if ci.isUnsafe || ci.isPartial then
        if let .thmInfo _ := ci then throwError "unsafe theorem {n}"
        unless n.toString.endsWith "._unsafe_rec" do throwError "unexpected helper {n}"
        IO.println s!"compiler-generated\t{mod}\t{n}"
        continue
      if let .axiomInfo _ := ci then throwError "new axiom {n}"
      let axs ← collectAxioms n
      for ax in axs do
        unless allowed.contains ax do throwError "unexpected {ax} in {n}"
      if let .thmInfo _ := ci then
        IO.println s!"theorem\t{mod}\t{n}\t{axs}"
        theorems := theorems + 1
      else
        IO.println s!"other\t{mod}\t{n}\t{axs}"
      count := count + 1
    total := total + count
    thms := thms + theorems
    IO.println s!"module\t{mod}\t{count}\t{theorems}"
  IO.println s!"audit\t{mods.size}\t{total}\t{thms}\tPASS"
