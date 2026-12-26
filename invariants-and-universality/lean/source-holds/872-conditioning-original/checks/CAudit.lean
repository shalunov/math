import CondSummable
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms
import Lean.CoreM

/-!
Audit the imported kernel declarations, including private and generated constants.
Follow types, bodies (theorems and opaque constants included), inductive metadata
and recursor rules. The predecessor of each visited name is a dependency witness.
The driver itself is outside the checked theorem modules.
-/

open Lean
namespace MatchingAudit

set_option maxHeartbeats 70000000

def foundation : Array Name := #[`Tape872, `Shell872, `Proper872, `Arithmetic872, `FirstHit872, `Statement872, `Turing872, `Outer872, `Index872, `Flatten872, `SupportStep872, `Graphs872, `GraphBase872, `History872, `Transfer872, `Set872, `Law872, `Assumptions872, `Cost872, `CodesRK872, `Draw872, `Order872, `Incidence872, `Zermelo872, `Guard872, `Erase872, `CodeCone, `RecCone, `RecIdCone, `JoinCone, `DyadicFinite, `DyadicLift, `DyadicPrice, `DyadicDouble, `DyadicEvents, `DyadicCompact, `DyadicRefine, `DyadicBudget, `DyadicUnion, `DyadicLaw, `DyadicOpenCode, `DyadicAE, `MatchOpen, `MatchTrade, `MatchProject, `MatchBlock, `MatchLaw, `MatchWords, `MatchSplit, `MatchMarkov, `MatchBad, `MatchBadOpen, `MatchSection, `MatchFubini, `MatchSplice, `MatchReverse, `MatchEmpty, `MatchBits, `MatchHalf, `MatchTail, `MatchTailCost, `MatchMajority, `MatchApprox, `MatchPrograms, `MatchDiffuse, `MatchForced, `MatchFreeze, `MatchObstruction, `MatchResidual, `CoinProject, `CoinLift, `CoinPositive, `CoinBudget, `CoinRemain, `CoinPeel, `CoinGain, `CoinBank, `CoinDensity, `CoinSplit, `Fiber, `SwapAE, `SwapMarked, `SwapFactor, `FiberTable, `FiberSlice, `UseTree, `UseRules, `UseLocal, `UseFamily, `UsePrograms, `UseBound, `UseBoundCode, `UseBoundRun, `UseBoundPrim, `UseBoundMu, `UseTrack, `UseAvoid, `UseOpen, `CoinInner, `UseClosed, `CoinCylinder, `UseVote, `UseSeek, `UseBallot, `MatchNarrow, `StakeNat, `StakeSplit, `StakeGame, `StakeStrategy, `StakeLedger, `StakeCut, `StakeBranch, `StakeTrace, `StakeCompact, `StakeRoom, `StakeTags, `StakeSquare, `StakeGlue, `StakeTickets, `StakeGrow, `StakeLevels, `StakeColor, `BallotCount, `BallotPrice, `BallotArith, `BallotQR, `BallotDigits, `BallotStream, `BallotList, `BallotName, `BallotTest, `BallotBank, `BallotSearch, `RowHybrid, `RowSection, `RowMeet, `RowContains, `RowTrim, `RowEscape, `RowUnary, `RowSolo, `RowJoint, `RowFinite, `MatchSupport, `ReadCap, `ReadPanel, `ReadTicket, `ReadBatch, `ReadBans, `ReadPlays, `ReadCharge, `ReadGame, `ReadClosed, `ReadHull, `ReadSpill, `ReadNode, `ReadPanels, `ReadSketch, `ReadPrune, `ReadPositive, `ReadPath, `ReadLimit, `ReadLift, `ReadClass, `ReadLaw, `ReadRoster, `ReadSerial, `ReadHigh, `ReadPersist, `ReadSafe, `ReadStep, `ReadChain, `ReadConverge, `ReadCapture, `ReadSingle, `ReadEdited, `ReadShift, `ReadClear, `ReadLusin, `ReadRaw, `ReadObstruction, `ReadRepresentative, `ReadSpread, `MatchReadback, `PredictNames, `PredictPiece, `PredictLabel, `PredictPanel, `PredictWindow, `PredictProgram, `PredictCompact, `PredictCompare, `PredictPair, `PredictResolution, `PredictTable, `PredictForecast, `PredictRecover, `PredictHeavy, `PredictBurst, `PredictFree, `PredictHalves, `PredictRows, `PredictPrice, `PredictWeave, `PredictSections, `PredictLoss, `PredictSaturate, `PredictDomain, `PredictDiffuse, `PredictColumn, `PredictMask, `PredictHeader, `PredictRecords, `PredictCodes, `PredictLookup, `PredictInstructions, `PredictCompile, `PredictSelect, `PredictTranslate, `PredictXPrice, `PredictOpposite, `PredictChildren, `PredictPaired, `PredictTwins, `PredictErrors, `PredictAlternative, `MatchPredict, `VBayes, `VCount, `VKernel, `VTables, `VRoll, `VJoint, `VObservation, `VPaths, `VMark]

def additions : Array Name := #[`CondCounts, `CondLift, `CondWeight, `CondCompare, `CondAdd, `CondTables, `CondCells, `CondCompact, `CondCover, `CondThreshold, `CondGap, `CondGraph, `CondChart, `CondSpill, `CondScore, `CondForecast, `CondRecords, `CondAnchor, `CondPanels, `CondField, `CondFit, `CondPool, `CondMax, `CondRun, `CondSmall, `CondWide, `CondQuota, `CondAccount, `CondWalk, `CondHorizon, `CondContinuity, `CondCofinal, `CondCoherent, `CondRescale, `CondRefine, `CondSeries, `CondSummable]

def allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

def kernelModule (m : Name) : Bool :=
  #[`Init,`Std].contains m.getRoot || foundation.contains m || additions.contains m

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def source (env : Environment) (n : Name) : CoreM Name := do
  let some i := env.getModuleIdxFor? n | throwError "unbound declaration {n}"
  return env.header.moduleNames[i]!

def sorted (s : NameSet) : Array Name := (Std.TreeSet.toArray s).qsort Name.lt

def forbidden (n : Name) : Bool :=
  let name := n.toString.toLower
  #["fullhistorynaturalad", "ambientad", "realcomplete", "real_complete", "standard872",
    "realcompletemodel", "fullhistory", "sorryax", "native_decide", "trustcompiler", "ofreducebool",
    "ofreducenat","mathlib","_root_.finite","internal_martin_cone_dichotomy","internal_martin_cone_ultrafilter"].any (fun t => name.contains t)

def dependencies (ci : ConstantInfo) : NameSet := Id.run do
  let mut deps := ci.getUsedConstantsAsSet
  if let .recInfo r := ci then
    for rule in r.rules do
      deps := (deps.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet
  return deps

def validate (env : Environment) (n : Name) : CoreM (Name × ConstantInfo) := do
  let m ← source env n
  unless kernelModule m do throwError "foreign module {m} used by {n}"
  if forbidden n then throwError "forbidden dependency {n}"
  if foundation.contains m || additions.contains m then
    unless (`IU872.ZF).isPrefixOf (privateToUserName n) do
      throwError "outside internal namespace {n} in {m}"
  let some ci := env.find? n | throwError "declaration not found {n}"
  if ci.isUnsafe || ci.isPartial then throwError "unsafe or partial declaration {n}"
  if ci.isAxiom && !allowedAxioms.contains n then throwError "unapproved axiom {n}"
  if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
    throwError "admitted term in {n}"
  return (m,ci)

def auditAxioms (n : Name) : CoreM (Array Name) := do
  let ax := (← Lean.collectAxioms n).qsort Name.lt
  for a in ax do
    unless allowedAxioms.contains a do throwError "unapproved axiom {a} in {n}"
  return ax

/-- Check the complete import boundary and the provenance of every new constant. -/
def inventory (env : Environment) : CoreM (Array Name) := do
  unless env.header.trustLevel == 0 do throwError "nonzero trust level"
  IO.println s!"TRUST {env.header.trustLevel}"
  if (env.getModuleIdx? `Standard872).isSome then throwError "forbidden import Standard872"
  for m in env.header.moduleNames do
    unless kernelModule m || m.getRoot == `Lean do throwError "unexpected import {m}"
  let mut roots := #[]
  for m in foundation ++ additions do
    let some i := env.getModuleIdx? m | throwError "missing module {m}"
    let data := env.header.moduleData[i]!
    let imports := data.imports.map (·.module)
    for parent in imports do
      unless kernelModule parent do throwError "unexpected project import {m} -> {parent}"
    IO.println s!"MODULE {m} declarations={data.constants.size} imports={imports}"
    if additions.contains m then
      unless !data.constants.isEmpty && data.constNames == data.constants.map (·.name) do
        throwError "inconsistent declaration table for {m}"
      if !data.extraConstNames.isEmpty then
        IO.println s!"EXTRA-IR {m} {data.extraConstNames.qsort Name.lt}"
      for n in data.constNames.qsort Name.lt do
        let (owner,ci) ← validate env n
        unless owner == m && !roots.contains n do throwError "ambiguous declaration {n}"
        if ci.isAxiom then throwError "new axiom {n}"
        roots := roots.push n
        let ax ← auditAxioms n
        IO.println s!"NEW {m} {kind ci} {n} axioms={ax}"
        IO.println s!"TYPE {n} {ci.levelParams} {ci.type}"
        IO.println s!"TYPE-DEPS {n} {sorted ci.type.getUsedConstantsAsSet}"
        if let some value := ci.value? true then
          IO.println s!"BODY-DEPS {n} {sorted value.getUsedConstantsAsSet}"
  IO.println s!"INVENTORY modules={additions.size} declarations={roots.size}"
  return roots

/-- Breadth first, with a path back to the root even for indirect dependencies. -/
def closure (env : Environment) (tag : String) (roots required : Array Name)
    (report : Bool) : CoreM Unit := do
  let mut pred : NameMap Name := {}
  let mut todo := roots
  for r in roots do pred := pred.insert r .anonymous
  let mut pos := 0
  let mut axioms := #[]
  let mut mods : NameSet := {}
  while pos < todo.size do
    let n := todo[pos]!
    pos := pos + 1
    let (m,ci) ← validate env n
    mods := mods.insert m
    if ci.isAxiom then axioms := axioms.push n
    if report then
      let some parent := pred.find? n | throwError "missing predecessor {n}"
      IO.println s!"CLOSURE {tag} {m} {kind ci} {n} from={parent}"
    for child in sorted (dependencies ci) do
      unless pred.contains child do
        pred := pred.insert child n
        todo := todo.push child
  axioms := axioms.qsort Name.lt
  if roots.size == 1 then
    let ax ← auditAxioms roots[0]!
    unless ax == axioms do throwError "axiom traversal mismatch for {tag}, {ax} vs {axioms}"
  for n in required do
    unless pred.contains n do throwError "missing required path in {tag} to {n}"
    let mut cur := n
    let mut path := []
    while !cur.isAnonymous do
      path := cur :: path
      let some parent := pred.find? cur | throwError "broken path to {cur}"
      cur := parent
    IO.println s!"PATH {tag} {n} {String.intercalate " -> " (path.map (·.toString))}"
  IO.println s!"CHECKED {tag} declarations={todo.size} axioms={axioms} modules={sorted mods}"


def heads : Array Name := #[`IU872.ZF.ZFAD.conditional_square_series,
  `IU872.ZF.ZFAD.coherent_grid,
  `IU872.ZF.ZFAD.conditional_series_set,
  `IU872.ZF.ZFAD.conditional_common,
  `IU872.ZF.ZFAD.conditional_square_bound,
  `IU872.ZF.ZFAD.conditional_maximal,
  `IU872.ZF.ZFAD.cc_continuity,
  `IU872.ZF.Ops.Model.cc_series_graph,
  `IU872.ZF.Ops.Model.cc_series_all,
  `IU872.ZF.Ops.Model.cc_coarsen,
  `IU872.ZF.Ops.Model.cc_log_mono,
  `IU872.ZF.Ops.Model.cc_down,
  `IU872.ZF.Ops.Model.cc_coherent,
  `IU872.ZF.Ops.Model.cc_bad_table,
  `IU872.ZF.Ops.Model.cc_limit_graph,
  `IU872.ZF.Ops.Model.cc_uniform_fail,
  `IU872.ZF.Ops.Model.cc_horizon,
  `IU872.ZF.Ops.Model.cc_finish,
  `IU872.ZF.Ops.Model.cc_walker,
  `IU872.ZF.Ops.Model.cc_log_step,
  `IU872.ZF.Ops.Model.cc_debit,
  `IU872.ZF.Ops.Model.cc_quote,
  `IU872.ZF.Ops.Model.cc_close,
  `IU872.ZF.Ops.Model.cc_wide,
  `IU872.ZF.Ops.Model.cc_thin,
  `IU872.ZF.Ops.Model.cc_union_bound,
  `IU872.ZF.Ops.Model.cc_run,
  `IU872.ZF.Ops.Model.cc_max_price,
  `IU872.ZF.Ops.Model.cc_aggregate,
  `IU872.ZF.Ops.Model.cc_pool_bound,
  `IU872.ZF.Ops.Model.cc_fit,
  `IU872.ZF.Ops.Model.cc_numeric,
  `IU872.ZF.Ops.Model.cc_field_same,
  `IU872.ZF.Ops.Model.cc_joint_stable,
  `IU872.ZF.ZFAD.paired_conditioning,
  `IU872.ZF.ZFAD.conditional_grid,
  `IU872.ZF.ZFAD.cc_full_set,
  `IU872.ZF.ZFAD.comparison_ready,
  `IU872.ZF.Ops.Model.cc_panels,
  `IU872.ZF.Ops.Model.cc_panel,
  `IU872.ZF.Ops.Model.cc_anchor,
  `IU872.ZF.Ops.Model.cc_records,
  `IU872.ZF.Ops.Model.cc_eventual,
  `IU872.ZF.Ops.Model.cc_calibrated_grid,
  `IU872.ZF.Ops.Model.cc_chart,
  `IU872.ZF.Ops.Model.cc_one_gap,
  `IU872.ZF.Ops.Model.cc_all_graph,
  `IU872.ZF.Ops.Model.cc_threshold,
  `IU872.ZF.Ops.Model.cc_full,
  `IU872.ZF.Ops.Model.cc_finite_cover,
  `IU872.ZF.Ops.Model.cc_uniform,
  `IU872.ZF.Ops.Model.cc_resolve,
  `IU872.ZF.Ops.Model.cc_class,
  `IU872.ZF.Ops.Model.cc_first,
  `IU872.ZF.Ops.Model.cc_separate,
  `IU872.ZF.Ops.Model.cc_gap,
  `IU872.ZF.Ops.Model.cc_clopen,
  `IU872.ZF.Ops.Model.cc_add,
  `IU872.ZF.Ops.Model.cc_total,
  `IU872.ZF.Ops.Model.cc_limit,
  `IU872.ZF.Ops.Model.cc_compare,
  `IU872.ZF.Ops.Model.cc_price,
  `IU872.ZF.Ops.Model.cc_lift,
  `IU872.ZF.Ops.Model.cc_prod]

#eval show CoreM Unit from do
  let env := (← getEnv).setExporting false
  let roots ← inventory env
  if env.contains `IU872.ZF.ZFAD.printed_matching_8_7_2 then
    throwError "Unexpected whole theorem in partial package"
  IO.println "ABSENT IU872.ZF.ZFAD.printed_matching_8_7_2"
  closure env "all-new" roots #[] true
  for n in heads do
    let (owner,ci) ← validate env n
    unless additions.contains owner && ci.isTheorem do throwError "invalid endpoint {n}"
    IO.println s!"HEAD {n} axioms={← auditAxioms n}"
  closure env "series" #[`IU872.ZF.ZFAD.conditional_square_series] #[`IU872.ZF.ZFAD.coherent_grid,
    `IU872.ZF.ZFAD.conditional_series_set,
    `IU872.ZF.ZFAD.conditional_common,
    `IU872.ZF.ZFAD.cc_continuity,
    `IU872.ZF.Ops.Model.cc_series_graph,
    `IU872.ZF.Ops.Model.cc_series_all,
    `IU872.ZF.Ops.Model.cc_coarsen,
    `IU872.ZF.Ops.Model.cc_log_mono,
    `IU872.ZF.Ops.Model.cc_down,
    `IU872.ZF.Ops.Model.cc_coherent,
    `IU872.ZF.Ops.Model.cc_bad_table,
    `IU872.ZF.Ops.Model.cc_limit_graph,
    `IU872.ZF.Ops.Model.cc_uniform_fail,
    `IU872.ZF.Ops.Model.cc_horizon,
    `IU872.ZF.Ops.Model.cc_finish,
    `IU872.ZF.Ops.Model.cc_walker,
    `IU872.ZF.Ops.Model.cc_log_step,
    `IU872.ZF.Ops.Model.cc_debit,
    `IU872.ZF.Ops.Model.cc_quote,
    `IU872.ZF.Ops.Model.cc_close,
    `IU872.ZF.Ops.Model.cc_wide,
    `IU872.ZF.Ops.Model.cc_thin,
    `IU872.ZF.Ops.Model.cc_union_bound,
    `IU872.ZF.Ops.Model.cc_run,
    `IU872.ZF.Ops.Model.cc_max_price,
    `IU872.ZF.Ops.Model.cc_aggregate,
    `IU872.ZF.Ops.Model.cc_pool_bound,
    `IU872.ZF.Ops.Model.cc_fit,
    `IU872.ZF.Ops.Model.cc_numeric,
    `IU872.ZF.Ops.Model.cc_field_same,
    `IU872.ZF.Ops.Model.cc_joint_stable,
    `IU872.ZF.Ops.Model.finite_maximal,
    `IU872.ZF.Ops.Model.finite_variance,
    `IU872.ZF.Ops.Model.mark_ind,
    `IU872.ZF.Ops.Model.vg_energy,
    `IU872.ZF.ZFAD.comparison_ready,
    `IU872.ZF.ZFAD.cc_full_set,
    `IU872.ZF.ZFAD.compare_observations,
    `IU872.ZF.ZFAD.prefix_spill,
    `IU872.ZF.ZFAD.closed_label,
    `IU872.ZF.Ops.Model.cc_panel,
    `IU872.ZF.Ops.Model.cc_anchor,
    `IU872.ZF.Ops.Model.cc_record_eq,
    `IU872.ZF.Ops.Model.cc_records,
    `IU872.ZF.Ops.Model.cc_score,
    `IU872.ZF.Ops.Model.cc_eventual,
    `IU872.ZF.Ops.Model.cc_chart,
    `IU872.ZF.Ops.Model.cc_gap,
    `IU872.ZF.Ops.Model.cc_all_graph,
    `IU872.ZF.Ops.Model.cc_threshold,
    `IU872.ZF.Ops.Model.cc_full,
    `IU872.ZF.Ops.Model.cc_finite_cover,
    `IU872.ZF.Ops.Model.cc_uniform,
    `IU872.ZF.Ops.Model.cc_resolve,
    `IU872.ZF.Ops.Model.cc_class,
    `IU872.ZF.Ops.Model.cc_first,
    `IU872.ZF.Ops.Model.cc_separate,
    `IU872.ZF.Ops.Model.cc_add,
    `IU872.ZF.Ops.Model.cc_total,
    `IU872.ZF.Ops.Model.cc_limit,
    `IU872.ZF.Ops.Model.cc_compare,
    `IU872.ZF.Ops.Model.cc_price,
    `IU872.ZF.Ops.Model.cc_lift,
    `IU872.ZF.Ops.Model.cc_prod,
    `IU872.ZF.Ops.Model.df_ind,
    `IU872.ZF.Ops.Model.dyadic_compact_tape,
    `IU872.ZF.Ops.Model.coin_prefix_price,
    `IU872.ZF.Ops.Model.coin_approx_prefix] true
  IO.println "AUDIT PASS — partial results only. No new axiom, admission, partial/unsafe proof dependency, ambient AD, Mathlib, Martin theorem or real-complete model."

end MatchingAudit
