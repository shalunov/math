import IU892DCategory
import IU892DDiffuse
import IU892DFirstInput
import IU892DSecondInput

/-! The environment ledger enumerates every imported module of this delta. Every declaration in this delta is audited transitively, including
generated declarations registered in the environment. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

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
    if mod.toString.startsWith "IU892D" then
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
#check arbitrary_baire
#check raw_test_baire
#check BM.local_game
#check category_last_fraction
#check category_grouped
#check category_select
#check large_seq_meet_category
#check CategoryPrefix.initial_meet
#check DMeasure.closed_subset_core
#check coded_envelopes
#check DMeasure.positive_closed_inside
#check DMeasure.failure_diffuse
#check DMeasure.completed_of_closed_pieces
#check DMeasure.first_input
#check DMeasure.second_input
#check Growth.usable_growth
#check DMeasure.match_iff
#check DMeasure.unary_match_iff
#check DMeasure.point_masses
#check DMeasure.finite_palette
#check DMeasure.unary_bank
#check DMeasure.color_bank
#check first_intersection
#check second_intersection
#print axioms arbitrary_baire
#print axioms DMeasure.failure_diffuse
#print axioms DMeasure.first_input
#print axioms DMeasure.second_input
#print axioms category_select
#print axioms Growth.usable_growth
end IU.SmallTests
