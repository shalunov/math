import IU1636Mixed
import Lean.Util.CollectAxioms
open Lean IU.Model1636 IU.Model1636.Steps IU.Model1636.Mixed
#check @IU1635.uni_locked_block_complete
#check @locked
#check @graph_to_named_table
#check @countable_palette
#check @successor_color_square
#check @Steps.table
#check @Steps.continue_graph
#check @Steps.successive
#check @Steps.realization
#check @Steps.lift_power
#check @Steps.same_ladders
#check @Hosts.successive_cases
#check @Hosts.Binary.successive_bounded
#check @Hosts.Ternary.successive_ternary
#check @IU1645.internalTensor
#print Intermediate
#print ModelData
#print NamedDecoder
#print NamedThetaPower
#print RelativeCCC
#print RelativeDense
#print IU1645.TensorName.Laws
#print IU1645.TensorName.embeds
#print IU1645.Problem.Cover
#print Hosts.Cases
#print EventuallyAll
#print Absorbs
#print Alternatives
#print Chain
#print GroupChain
#print Rows
#print Calculation
#check @Mixed.tensor_family
#check @Mixed.group_family
#check @Mixed.tensor_chain
#check @Mixed.group_chain
#check @Mixed.Absorbs.minimum
#check @Mixed.successive_mixed
#print axioms Steps.relative_upper
#print axioms Steps.relative_lower
#print axioms Steps.relative_ccc
#print axioms Steps.no_evaluation
#print axioms Steps.named_theta_power
#print axioms Steps.raw_sizes
#print axioms Steps.ground_mismatch
#print axioms Mixed.Presentation.laws
#print axioms Mixed.Presentation.embed
#print axioms Mixed.tensor_family
#print axioms Mixed.group_family
#print axioms Mixed.same_tensor
#print axioms Mixed.tensor_chain
#print axioms Mixed.group_chain
#print axioms Mixed.Absorbs.minimum
#print axioms Mixed.rows
#print axioms Mixed.on_product
#print axioms Mixed.successive_mixed

run_cmd do
  let names := #[`RelativeBasis1636,
    `RelativeDensity1636,
    `RelativeChain1636,
    `MixedSections1636,
    `MixedFamily1636,
    `MixedCodes1636,
    `MixedLocal1636,
    `MixedTower1636,
    `NamePower1636,
    `RawSize1636,
    `MixedCofinal1636,
    `MixedAbsorb1636,
    `MixedMinimum1636,
    `MixedRows1636,
    `IU1636Mixed]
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
