import ExtensionGround1636
import Lean.Util.CollectAxioms

open Lean IU.Model1636
#print IU.Model1636.Steps.GroundGCH
#check @Integral.successive_integral
#check @Integral.nonstandard
#print Mixed.Calculation
#print Steps.ModelData
#check @Steps.ordinary_hosts
#check @varieties_of_data
#check @borelHosts_of_kunen
#check @InvariantsUniversality.BorelCycles.borel_multilinear_operations
#print InvariantsUniversality.BorelCycles.Universal
#print InvariantsUniversality.KunenBorel.Kunen
#print BorelHosts
#print Varieties
#print IU.Model1636.Extension.Obj
#print IU.Model1636.Extension.sat
#print IU.Model1636.Extension.ZFC
#print IU.Model1636.Extension.Initial
#print IU.Model1636.Extension.Next
#print IU.Model1636.Extension.Regular
#print IU.Model1636.Extension.Arithmetic
#print IU.Model1636.Extension.Alephs
#print IU.Model1636.Extension.Arr
#print IU.Model1636.Extension.FunctionSet
#print IU.Model1636.Extension.NaturalOrder
#print IU.Model1636.Extension.UniversalAt
#print IU.Model1636.Extension.UniversalSquare
#print IU.Model1636.Extension.BitTests
#print IU.Model1636.Extension.IsOpenFamily
#print IU.Model1636.Extension.FSigmaSquare
#print IU.Model1636.Extension.Club
#print IU.Model1636.Extension.LadderMatrix
#print IU.Model1636.Extension.Guessing
#print IU.Model1636.Extension.BinaryTest
#print IU.Model1636.Extension.SquareBorel
#print IU.Model1636.Extension.Kunen
#print IU.Model1636.Extension.Interpreted
#check @IU.Model1636.Extension.truth
#print axioms IU.Model1636.Extension.truth
#check @IU.Model1636.Extension.witness
#print axioms IU.Model1636.Extension.witness
#check @IU.Model1636.Extension.separation
#print axioms IU.Model1636.Extension.separation
#check @IU.Model1636.Extension.replacement
#print axioms IU.Model1636.Extension.replacement
#check @IU.Model1636.Extension.choice
#print axioms IU.Model1636.Extension.choice
#check @IU.Model1636.Extension.zfc
#print axioms IU.Model1636.Extension.zfc
#check @IU.Model1636.Extension.projection
#print axioms IU.Model1636.Extension.projection
#check @IU.Model1636.Extension.successive_face
#print axioms IU.Model1636.Extension.successive_face
#check @IU.Model1636.Extension.alephs
#print axioms IU.Model1636.Extension.alephs
#check @IU.Model1636.Extension.natural_order
#print axioms IU.Model1636.Extension.natural_order
#check @IU.Model1636.Extension.exponent
#print axioms IU.Model1636.Extension.exponent
#check @IU.Model1636.Extension.change_square
#print axioms IU.Model1636.Extension.change_square
#check @IU.Model1636.Extension.regular
#print axioms IU.Model1636.Extension.regular
#check @IU.Model1636.Extension.guessing
#print axioms IU.Model1636.Extension.guessing
#check @IU.Model1636.Extension.binary_test
#print axioms IU.Model1636.Extension.binary_test
#check @IU.Model1636.Extension.all_kunen
#print axioms IU.Model1636.Extension.all_kunen
#check @IU.Model1636.Extension.borel_decoder
#print axioms IU.Model1636.Extension.borel_decoder
#check @IU.Model1636.Extension.interpret
#print axioms IU.Model1636.Extension.interpret
#check @IU.Model1636.Extension.successive_extension
#print axioms IU.Model1636.Extension.successive_extension
#check @IU.Model1636.Extension.product_outside_trace
#print axioms IU.Model1636.Extension.product_outside_trace
#check @IU.Model1636.Extension.unbounded_arity
#print axioms IU.Model1636.Extension.unbounded_arity
#check @IU.Model1636.Extension.ambient_bound
#print axioms IU.Model1636.Extension.ambient_bound

run_cmd do
  let names := #[`ExtensionCore1636,
    `ExtensionQuantifiers1636,
    `ExtensionSets1636,
    `ExtensionRelations1636,
    `ExtensionCharts1636,
    `ExtensionDecoder1636,
    `ExtensionPrefixes1636,
    `ExtensionOpens1636,
    `ExtensionFSigma1636,
    `ExtensionRoster1636,
    `ExtensionPowers1636,
    `ExtensionInitial1636,
    `ExtensionFace1636,
    `ExtensionSchemas1636,
    `ExtensionFoundation1636,
    `ExtensionChoice1636,
    `ExtensionZFC1636,
    `ExtensionOrdinal1636,
    `ExtensionSuccessor1636,
    `ExtensionOmega1636,
    `ExtensionMaps1636,
    `ExtensionOrder1636,
    `ExtensionStages1636,
    `ExtensionClubs1636,
    `ExtensionLadders1636,
    `ExtensionGuess1636,
    `ExtensionFunctions1636,
    `ExtensionSequences1636,
    `ExtensionRegular1636,
    `ExtensionGraph1636,
    `ExtensionBinary1636,
    `ExtensionRepresent1636,
    `ExtensionSquare1636,
    `ExtensionExponent1636,
    `ExtensionSigma1636,
    `ExtensionMeasurable1636,
    `ExtensionRectangles1636,
    `ExtensionKunen1636,
    `ExtensionBorel1636,
    `IU1636Extension,
    `ExtensionTrace1636,
    `ExtensionAmbient1636,
    `ExtensionArity1636,
    `ExtensionGround1636]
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
