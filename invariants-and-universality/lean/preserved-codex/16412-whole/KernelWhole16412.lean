import Lean
import Lean.Replay

/-! Independent kernel environment with the two unmodified imports.
Only WholeSpectrum16412 is supplied as a batch of new declarations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `GroundValues16412}, {module := `CentralOmission16410}] {} 0
  let k := base.toKernelEnv
  let m := `WholeSpectrum16412
  if base.header.moduleNames.contains m then throw (IO.userError "target preloaded")
  let (md, _) ← readModuleData (← findOLean m)
  for imp in md.imports do
    unless base.header.moduleNames.contains imp.module do throw (IO.userError s!"missing {imp.module}")
  for pre in #[`IU16410.internal_omission_and_negatives, `IU16410.Spectrum.spectrum_iff_corollary,
      `IU16410.Spectrum.spectrum_iff_discrete, `IU16410.Spectrum.uniform_16412,
      `IU16410.Spectrum.concrete_16412, `IU16410.Spectrum.from_GCH] do
    let some (.thmInfo _) := k.find? pre | throw (IO.userError s!"missing prerequisite {pre}")
    IO.println s!"IMPORTED {pre}"
  let mut batch : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  for c in md.constants do
    unless !batch.contains c.name && (k.find? c.name).isNone do
      throw (IO.userError s!"duplicate {c.name}")
    if c.isPartial || c.isUnsafe then throw (IO.userError s!"non-total {c.name}")
    if let .axiomInfo _ := c then throw (IO.userError s!"postulate {c.name}")
    if let .thmInfo _ := c then count := count + 1
    batch := batch.insert c.name c
  let checked ← k.replay batch
  for (n, _) in batch do
    if (checked.find? n).isNone then throw (IO.userError s!"missing after check {n}")
  for name in #[`IU16410.Spectrum.exact_spectrum_16412, `IU16410.Spectrum.common_attainment,
      `IU16410.Spectrum.both_branches, `IU16410.Spectrum.uniform_exact_16412,
      `IU16410.Spectrum.whole_16412, `IU16410.Spectrum.whole_from_GCH_16412] do
    let some (.thmInfo _) := checked.find? name | throw (IO.userError s!"missing theorem {name}")
    IO.println s!"KERNEL OK {name}"
  IO.println s!"PASS {m} {batch.size} constants {count} theorem objects"
