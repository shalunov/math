import IU892MCategory

/-! The environment ledger enumerates every imported module of this single
chain. Every declaration in this delta is audited transitively, including
generated declarations registered in the environment. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]


open Lean in
run_cmd do
  let env ← getEnv
  let mut n := 0
  for (mod,data) in env.header.moduleNames.zip env.header.moduleData do
    let path ← Lean.findOLean mod
    let imports := String.intercalate "," (data.imports.toList.map fun i => i.module.toString)
    IO.println s!"module\t{mod}\t{path}\t{imports}"
    if mod.toString.startsWith "IU892M" then
      for name in data.constNames ++ data.extraConstNames do
        if env.contains name then
          let used ← Lean.collectAxioms name
          for ax in used do
            unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "unexpected axiom {ax} in {name}"
          let axs := String.intercalate "," (used.toList.map fun a => a.toString)
          IO.println s!"checked\t{mod}\t{name}\t{axs}"
          n := n + 1
        else
          if data.constNames.contains name then throwError "unavailable declaration {name}"
          IO.println s!"compiler_only\t{mod}\t{name}"
  IO.println s!"audited\t{n}"

#check sentence_read
#check exact_target
#check choose_reals
#check large_succ
#check empty_select
#check grouped_choices
#check read_chosen
#check comeager_of_nonmeager_tests
#check first_intersection
#check second_intersection

end IU.SmallTests
