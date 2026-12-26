import LeanChecker
open Lean
#eval show IO Unit from do
  for m in [`CondCounts, `CondLift, `CondWeight, `CondCompare, `CondAdd, `CondTables, `CondCells, `CondCompact, `CondCover, `CondThreshold, `CondGap, `CondGraph, `CondChart, `CondSpill, `CondScore, `CondForecast, `CondRecords, `CondAnchor, `CondPanels, `CondField, `CondFit, `CondPool, `CondMax, `CondRun, `CondSmall, `CondWide, `CondQuota, `CondAccount, `CondWalk, `CondHorizon, `CondContinuity, `CondCofinal, `CondCoherent, `CondRescale, `CondRefine, `CondSeries, `CondSummable] do
    IO.println s!"replaying {m}"
    replayFromImports m
    IO.println s!"accepted {m}"
