import InternalReadings1634
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#check @IU1635.uni_locked_block_complete
#check @IU1634.FaceRead.join_at
#check @IU.Model1636.Steps.continue_graph
#check @IU1634.Finish.lmsw56_forcing
#print IU1634.Finish.FourOutcome
#print IU1634.Finish.PlainOutcome
#print IU1634.Finish.CohenOutcome
#print IU1634.Finish.PositiveOutcome

open IU1634.Internal
#print IU1634.Internal.Ground
#print IU1634.Internal.Levels
#print IU1634.Internal.FirstStages
#print IU1634.Internal.Plain
#print IU1634.Internal.Comparison
#print IU1634.Internal.Continuation
#print IU1634.Internal.IsStage
#print IU1634.Internal.IsLocked
#print IU1634.Internal.IsPair
#print IU1634.Internal.Bank
#print IU1634.Internal.StageFunction
#print IU1634.Internal.AllFSigma
#print IU1634.Internal.RealIndex
#print IU1634.Internal.NoCollapse
#print IU1634.Internal.DisplayLow
#print IU1634.Internal.Remaining
#check @IU1634.Internal.internal_orders
#print axioms IU1634.Internal.internal_orders
#check @IU1634.Internal.Ground.levels
#print axioms IU1634.Internal.Ground.levels
#check @IU1634.Internal.IsCohen.realize
#print axioms IU1634.Internal.IsCohen.realize
#check @IU1634.Internal.read_set
#print axioms IU1634.Internal.read_set
#check @IU1634.Internal.order_truth
#print axioms IU1634.Internal.order_truth
#check @IU1634.Internal.first_stages_read
#print axioms IU1634.Internal.first_stages_read
#check @IU1634.Internal.first_faces
#print axioms IU1634.Internal.first_faces
#check @IU1634.Internal.first_arithmetic
#print axioms IU1634.Internal.first_arithmetic
#check @IU1634.Internal.internal_balance
#print axioms IU1634.Internal.internal_balance
#check @IU1634.Internal.comparison_arithmetic
#print axioms IU1634.Internal.comparison_arithmetic
#check @IU1634.Internal.continuation_read
#print axioms IU1634.Internal.continuation_read
#check @IU1634.Internal.common_graph
#print axioms IU1634.Internal.common_graph
#check @IU1634.Internal.same_reals
#print axioms IU1634.Internal.same_reals
#check @IU1634.Internal.excluded
#print axioms IU1634.Internal.excluded
#check @IU1634.Internal.tests_fsigma
#print axioms IU1634.Internal.tests_fsigma
#check @IU1634.Internal.Decision.read
#print axioms IU1634.Internal.Decision.read

open Lean
run_cmd do
  let localModules := [`InternalProducts1634, `CodedMaps1634, `GroundCoding1634, `ActualNames1634, `GroundCohen1634, `InternalScale1634, `CohenRealization1634, `GroundProduct1634, `RealRows1634, `ActualReals1634, `CohenProducts1634, `InternalM31634, `LockedSets1634, `LockOrder1634, `GraphCodes1634, `SignedSyntax1634, `StageOrders1634, `FirstProjection1634, `HostTrace1634, `SameHost1634, `GroundRecords1634, `InstructionTests1634, `PairTests1634, `PairOrder1634, `TableName1634, `PositiveBits1634, `BitDense1634, `PairReals1634, `WeightName1634, `CylinderTests1634, `StageFunction1634, `ActualTopology1634, `TraceExclusion1634, `ComparisonOrders1634, `InternalSystems1634, `GroundBalance1634, `ArithmeticTransport1634, `FourCoordinates1634, `InternalReadings1634]
  let env ← getEnv
  let mut total := 0
  for source in localModules do
    let some ix := env.header.moduleNames.idxOf? source
      | throwError "Missing {source}"
    let data := env.header.moduleData[ix]!
    let before := total
    for decl in data.constNames.qsort Name.lt do
      let used ← collectAxioms decl
      for ax in used do
        unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
          throwError "Unexpected dependency {ax} in {decl}"
      IO.println s!"verified\t{source}\t{decl}\t{used}"
      total := total + 1
    if total == before then throwError "No declarations audited for {source}"
  IO.println s!"Audited {total} declarations across {localModules.length} modules"
