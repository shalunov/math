module
import Lean.Replay
import Lean.Util.FoldConsts
import Lean.Environment
open Lean
namespace EmptyKernel43
structure Bank where
  seen : NameSet := {}
  index : Std.HashMap Name (ConstantInfo × Name) := {}
  regions : Array CompactedRegion := #[]
abbrev Loader := StateRefT Bank IO
unsafe def load (m : Name) : Loader Unit := do
  if (←get).seen.contains m then return
  modify fun s=>{s with seen:=s.seen.insert m}
  let f ← findOLean m
  let pub ← CompactedRegion.read (α:=ModuleData) f #[]
  let mut active := pub.1
  let mut regs := #[pub.2]
  if active.isModule then
    let srv ← CompactedRegion.read (α:=ModuleData) (OLeanLevel.server.adjustFileName f) regs
    regs := regs.push srv.2
    let priv ← CompactedRegion.read (α:=ModuleData) (OLeanLevel.private.adjustFileName f) regs
    regs := regs.push priv.2
    active := priv.1
  for i in pub.1.imports do load i.module
  unless active.constNames.size == active.constants.size do throw <| IO.userError s!"Invalid table {m}"
  modify fun s=>{s with regions:=s.regions++regs}
  for n in active.constNames, ci in active.constants do
    unless n == ci.name do throw <| IO.userError s!"Corrupt constant name {m}: {n}"
    -- Duplicate generated private proof names occur in independent elaboration units.
    -- Only accept duplicates with literally the same theorem type and parameters.
    if let some (ci₀,_) := (←get).index[n]? then
      if ci₀ != ci then
        match ci₀,ci with
        | .thmInfo a,.thmInfo b => unless a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do throw <| IO.userError s!"Incompatible duplicate theorem {n}"
        | _,_ => if ci₀.type != ci.type || ci₀.value? (allowOpaque:=true) != ci.value? (allowOpaque:=true) then throw <| IO.userError s!"Incompatible duplicate declaration {n}"
    else modify fun s=>{s with index:=s.index.insert n (ci,m)}
  let k := (←get).seen.size
  if k % 500 == 0 then IO.eprintln s!"Indexing original module closure {m}; {k} modules discovered"
structure Closure where
  cert : Std.HashMap Name ConstantInfo := {}
  axes : NameSet := {}
  owners : NameSet := {}
abbrev Reach := StateRefT Closure IO
partial def walk (bank : Bank) (n : Name) : Reach Unit := do
  if (←get).cert.contains n then return
  let some (ci,owner) := bank.index[n]? | throw <| IO.userError s!"Missing declaration {n}"
  if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial in reachable cone: {n}"
  modify fun s=>{s with cert:=s.cert.insert n ci, owners:=s.owners.insert owner}
  if let .axiomInfo _ := ci then
    unless [`propext,`Classical.choice,`Quot.sound].contains n do throw <| IO.userError s!"Unexpected axiom {n}"
    modify fun s=>{s with axes:=s.axes.insert n}
  for d in ci.getUsedConstantsAsSet do walk bank d
  match ci with
  | .inductInfo a => for d in a.all do walk bank d
  | .ctorInfo a => walk bank a.induct
  | .recInfo a => for d in a.all do walk bank d
  | .quotInfo _ => for d in [`Eq,`Quot,`Quot.mk,`Quot.ind,`Quot.lift] do walk bank d
  | _ => pure ()
end EmptyKernel43
/-- Recheck the two fixed public declarations for each checkpoint. -/
public unsafe def main (args : List String) : IO Unit := do
  let (owner, root, roots) ← match args with
    | ["reduction"] => pure (`CurveDensityFromExistence, `EAC.CurveLift.density_of_existence,
        [`EAC.CurveLift.density_of_existence, `EAC.CurveLift.outside_closed])
    | ["endpoint"] => pure (`EACCurveDensity, `EAC.curve_exponential_points_zariski_dense,
        [`EAC.curve_exponential_points_zariski_dense, `EAC.curve_exponential_point_outside_closed])
    | _ => throw <| IO.userError "Expected reduction or endpoint"
  initSearchPath (← findSysroot)
  let (_, bank) ← (EmptyKernel43.load owner).run {}
  for n in roots do
    let some (.thmInfo _, mod) := bank.index[n]? | throw <| IO.userError s!"Missing theorem {n}"
    unless mod == owner do throw <| IO.userError s!"Unexpected owner {mod} for {n}"
  let some (.thmInfo t, _) := bank.index[root]? | throw <| IO.userError "Missing primary target"
  let targetType := Expr.const `EAC.CurveTarget []
  if args == ["endpoint"] then
    unless t.type == targetType do throw <| IO.userError "Wrong curve-density target type"
  else
    let .forallE _ dom body _ := t.type | throw <| IO.userError "Expected a reduction"
    unless dom == .const `EAC.ExistenceTarget [] && body == targetType do
      throw <| IO.userError "Wrong reduction type"
  let (_, c) ← (roots.forM (EmptyKernel43.walk bank)).run {}
  if args == ["endpoint"] then
    unless c.cert.contains `EAC.surface_exponential_algebraic_closedness do
      throw <| IO.userError "The original existence theorem is absent from the cone"
  unless c.axes.size == 3 do throw <| IO.userError s!"Unexpected axioms {c.axes.toList}"
  let qparts := [`Quot.mk, `Quot.lift, `Quot.ind]
  let fresh := (← mkEmptyEnvironment 0).toKernelEnv
  for n in roots do
    if (fresh.find? n).isSome then throw <| IO.userError s!"The target {n} was already present"
  IO.eprintln s!"Rechecking {c.cert.size} declarations in a fresh stock kernel, trustLevel=0"
  let checked ← fresh.replay (qparts.foldl (fun m n => m.erase n) c.cert)
  for n in roots ++ (`Quot :: qparts) do
    if let some original := c.cert[n]? then
      unless checked.find? n == some original do throw <| IO.userError s!"Proof mismatch for {n}"
  IO.println s!"PASS {args}: {roots}; indexed={bank.seen.size}; reachable={c.cert.size}; owners={c.owners.size}; axioms={c.axes.toList}"
