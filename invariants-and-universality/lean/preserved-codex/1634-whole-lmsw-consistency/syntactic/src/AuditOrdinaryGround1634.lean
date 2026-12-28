import BareCardinal1634
import BareSuccessor1634
import BareEnumeration1634
import BareAleph1634
import OrdinaryGround1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Bare.omega_ord
#print axioms IU1634.Bare.omega_ord
#check @IU1634.Bare.next_exists
#print axioms IU1634.Bare.next_exists
#check @IU1634.Bare.aleph_exists
#print axioms IU1634.Bare.aleph_exists
#check @IU1634.Syntax.expand_exists
#print axioms IU1634.Syntax.expand_exists
#check @IU1634.Syntax.con_ordinary
#print axioms IU1634.Syntax.con_ordinary
#check @IU1634.Syntax.ordinary_gch
#print axioms IU1634.Syntax.ordinary_gch
#check @IU1634.Native.expanded_quotient
#print axioms IU1634.Native.expanded_quotient
#check @IU1634.Native.ordinary_products
#print axioms IU1634.Native.ordinary_products
open Lean
run_cmd do
  let localModules := [`BareCardinal1634, `BareSuccessor1634, `BareEnumeration1634, `BareAleph1634, `OrdinaryGround1634]
  let env ← getEnv
  for source in localModules do
    let some idx := env.header.moduleNames.idxOf? source
      | throwError "Missing module {source}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty module {source}"
    for decl in names.qsort Name.lt do
      let used ← collectAxioms decl
      for ax in used do
        unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
          throwError "Unexpected dependency {ax} in {decl}"
      IO.println s!"verified\t{source}\t{decl}\t{used}"

