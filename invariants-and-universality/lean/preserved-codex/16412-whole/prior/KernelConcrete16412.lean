import Lean
import Lean.Replay

/-! Check the production declarations against a fresh kernel environment
containing just the public prerequisites. No audit code enters that kernel. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let order := (← IO.FS.lines "modules.txt").map String.toName
  let initial ← importModules #[{module := `ExactSpectrum16412}, {module := `SkolemTransfer16410},
      {module := `InternalOmittedGraph16410}, {module := `CohenConcreteExtension16410}] {} 0
  let mut allowed := initial.header.moduleNames
  let mut batch : Std.HashMap Name ConstantInfo := {}
  let mut thms := 0
  let k := initial.toKernelEnv
  for m in order do
    if allowed.contains m then throw (IO.userError s!"preloaded {m}")
    let (data, _) ← readModuleData (← findOLean m)
    for imp in data.imports do
      unless allowed.contains imp.module do throw (IO.userError s!"missing {imp.module}")
    for d in data.constants do
      if (k.find? d.name).isSome || batch.contains d.name then throw (IO.userError s!"overlap {d.name}")
      if d.isUnsafe || d.isPartial then throw (IO.userError s!"non-total {d.name}")
      if let .axiomInfo _ := d then throw (IO.userError s!"axiom {d.name}")
      if let .thmInfo _ := d then thms := thms + 1
      batch := batch.insert d.name d
    allowed := allowed.push m
    IO.println s!"MODULE {m} {data.constants.size}"
  let result ← k.replay batch
  for (n, _) in batch do
    unless (result.find? n).isSome do throw (IO.userError s!"missing after check {n}")
  for n in #[`IU16410.Spectrum.ordinary_section, `IU16410.Spectrum.comparison,
      `IU16410.Spectrum.spectrum_iff_corollary, `IU16410.Spectrum.minimum_all,
      `IU16410.Spectrum.spectrum_map, `IU16410.Spectrum.name_schedule,
      `IU16410.Spectrum.threshold_iff, `IU16410.Spectrum.failure_iff,
      `IU16410.Spectrum.concrete_16412, `IU16410.Spectrum.from_GCH,
      `IU16410.Spectrum.agrees_iff, `IU16410.Spectrum.uniform_16412] do
    let some (.thmInfo _) := result.find? n | throw (IO.userError s!"no theorem {n}")
    IO.println s!"KERNEL OK {n}"
  IO.println s!"PASS {order.size} modules {batch.size} declarations {thms} theorem objects"
