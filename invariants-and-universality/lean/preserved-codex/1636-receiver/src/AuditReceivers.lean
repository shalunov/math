import IU1636Receivers
import Lean.Util.CollectAxioms
open Lean IU.Model1636

#check @IU1633.uni_fsigma
#check @IU1635.LockedBlock
#check @from_positive
#check @receive_locked
#check @receive_realization
#check @after_graph_published
#check @receive_hosts
#check @coexistence_of_named_test
#print Intermediate
#print CountablePower
#print GuessTruth
#print NamedOne
#print FinalData
#print Realized
#print NamedBits
#print RealTargets
#print FinalPower
#print Coexistence
#print SquareBits
#print Varieties
#print BorelHosts
#print FixedOutputHosts
#print axioms IU1633.uni_fsigma
#print axioms receive_locked
#print axioms receive_realization
#print axioms receive_hosts
#print axioms after_graph_published
#print axioms coexistence_of_named_test

/- Audit every declaration contributed by the new proof files,
including auxiliary declarations. -/
run_cmd do
  let env ← getEnv
  let mut files : Nat := 0
  let mut consts : Nat := 0
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless m.toString.startsWith "IU1636" do continue
    files := files + 1
    if d.constNames.isEmpty then throwError "Empty module {m}"
    for c in d.constNames.qsort Name.lt do
      unless env.contains c do throwError "No declaration for {c}"
      let axs ← collectAxioms c
      IO.println s!"{m}\t{c}\t{axs}"
      for a in axs do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {c}"
      consts := consts + 1
  unless files == 24 do throwError "Wrong module count {files}"
  IO.println s!"Checked {consts} declarations in {files} new modules."
