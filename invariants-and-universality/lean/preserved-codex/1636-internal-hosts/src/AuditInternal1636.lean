import IU1636Internal
import Lean.Util.CollectAxioms
open Lean IU.Model1636 IU.Model1636.Hosts
#check @Steps.successive
#check @Steps.continue_graph
#check @Hosts.sealed_ladder
#check @Hosts.interval_bound
#check @Hosts.binary
#check @Hosts.finite_operations
#check @Hosts.bits_named
#check @Hosts.partial_factor
#check @Hosts.tensor_factor
#check @Hosts.group_factor
#check @Hosts.all_weak
#check @Semi.quotient_model
#check @Semi.Nodes.LabelsFor.receive
#check @Semi.positive_host
#check @Semi.negative_hosts
#check @Semi.arbitrary_size
#check @Hosts.Cases.checked_equations
#check @Hosts.on_product
#check @Hosts.retained
#check @Hosts.successive_cases
#print Steps.ModelData
#print Steps.NamedDecoder
#print NamedBits
#print RealTargets
#print Hosts.Borel
#print Hosts.Operation
#print Hosts.Factor
#print Hosts.Tables
#print IU1645.TensorName
#print IU1645.TensorName.Laws
#print IU1645.TensorName.embeds
#print IU1645.GroupName.embedsBy
#print IU1645.Problem.Cover
#print IU1645.Problem.Exact
#print Semi
#print Semi.Laws
#print Semi.Theory
#print Semi.Models
#print Semi.Counter
#print Semi.Embeds
#print Semi.external
#print Semi.bad
#print Semi.largeFailure
#print Semi.unboundedBad
#print Semi.Triple
#print Semi.Positive
#print Semi.Negative
#print Hosts.Cases
#print axioms Hosts.interval_bound
#print axioms Hosts.finite_operations
#print axioms Hosts.tables
#print axioms Semi.positive_host
#print axioms Semi.negative_hosts
#print axioms Semi.arbitrary_size
#print axioms Hosts.Cases.checked_equations
#print axioms Hosts.on_product
#print axioms Hosts.retained
#print axioms Hosts.successive_cases

run_cmd do
  let names := #[`IU1636HostWindows,
    `IU1636NamedInterval,
    `IU1636Semigroup,
    `IU1636Stalk,
    `IU1636Guest,
    `IU1636Realize,
    `IU1636HostTests,
    `IU1636SemigroupExact,
    `IU1636BorelDecoder,
    `IU1636BorelWitnesses,
    `IU1636NilTests,
    `IU1636Nodes,
    `IU1636NodeEquality,
    `IU1636NodeLabels,
    `IU1636NodeEmbedding,
    `IU1636SemigroupRow,
    `IU1636ArbitraryFailures,
    `IU1636Internal]
  let env ← getEnv
  let mut files : Nat := 0
  let mut consts : Nat := 0
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless names.contains m do continue
    files := files + 1
    if d.constNames.isEmpty then throwError "Empty module {m}"
    for c in d.constNames.qsort Name.lt do
      unless env.contains c do throwError "No declaration for {c}"
      let axs ← collectAxioms c
      IO.println s!"{m}\t{c}\t{axs}"
      for a in axs do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {c}"
      consts := consts + 1
  unless files == names.size do throwError "Wrong module count {files}"
  IO.println s!"Checked {consts} declarations in {files} new modules."
