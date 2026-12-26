import Lean
import Lean.Replay

/-! Rebuild only the new declaration graph in a kernel initially independent
of every new olean. Load the published imports once as the common base. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let listed := (← IO.FS.lines "modules.txt").map String.toName
  let base ← importModules #[{module := `OrdinaryFromModel}, {module := `FixedResult16410}] {} 0
  let mut k := base.toKernelEnv
  let mut all : Std.HashMap Name ConstantInfo := {}
  let mut seen := base.header.moduleNames
  let mut thms := 0
  for m in listed do
    if seen.contains m then throw (IO.userError s!"Module already loaded {m}")
    let (data, _) ← readModuleData (← findOLean m)
    for d in data.imports do
      unless seen.contains d.module do throw (IO.userError s!"Missing {d.module} before {m}")
    for c in data.constants do
      if c.isUnsafe || c.isPartial then throw (IO.userError s!"Non-total {c.name}")
      if let .axiomInfo _ := c then throw (IO.userError s!"Axiom {c.name}")
      if let .thmInfo _ := c then thms := thms + 1
      if all.contains c.name || (k.find? c.name).isSome then throw (IO.userError s!"Duplicate {c.name}")
      all := all.insert c.name c
    seen := seen.push m
    IO.println s!"Read {m} {data.constants.size}"
  k ← k.replay all
  for (n, _) in all do
    if (k.find? n).isNone then throw (IO.userError s!"Missing after replay {n}")
  for goal in #[`IU16410.Spectrum.name_bound, `IU16410.Spectrum.powers_large,
      `IU16410.Spectrum.one_universal, `IU16410.Spectrum.restricted_eq,
      `IU16410.Spectrum.small_spectrum, `IU16410.Spectrum.large_spectrum,
      `IU16410.Spectrum.printed_16412, `IU16410.Spectrum.from_pair,
      `IU16410.Spectrum.from_filter, `IU16410.Spectrum.from_16410] do
    let some (.thmInfo _) := k.find? goal | throw (IO.userError s!"Missing theorem {goal}")
    IO.println s!"KERNEL OK {goal}"
  IO.println s!"PASS {listed.size} modules {all.size} declarations {thms} theorems no project axioms"
