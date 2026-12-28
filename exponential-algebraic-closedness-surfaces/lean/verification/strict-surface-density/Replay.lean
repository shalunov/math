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
public unsafe def main (args : List String) : IO Unit := do
  let density := `EAC.strict_surface_exponential_density
  let (modName, root) ← match args with
    | ["slice"] => pure (`EACPairedOpenSlice, `EAC.ResultI.slice_paired_open)
    | ["surface"] => pure (`EACStrictSurfaceDensity, `EAC.strict_surface_avoids_closed)
    | _ => throw <| IO.userError "expected slice or surface"
  initSearchPath (←findSysroot)
  IO.eprintln "Indexing the privately stored proof bodies."
  let (_, bank) ← (EmptyKernel43.load modName).run {}
  let some (.thmInfo t, owner) := bank.index[root]? | throw <| IO.userError s!"missing theorem {root}"
  unless owner == modName do throw <| IO.userError s!"wrong theorem owner: {owner}"
  let (_, c) ← (EmptyKernel43.walk bank root).run {}
  if args == ["surface"] then
    let some (.thmInfo d, downer) := bank.index[density]? | throw <| IO.userError "missing strict density theorem"
    unless downer == modName && d.type == .const `EAC.StrictTarget [] do
      throw <| IO.userError s!"wrong strict density owner or type: {downer} {repr d.type}"
    unless c.cert.contains density do throw <| IO.userError "closed avoidance does not depend on strict density"
  unless c.axes.size == 3 do throw <| IO.userError s!"unexpected axioms {c.axes.toList}"
  IO.eprintln s!"Indexed {bank.seen.size} imported modules; {c.cert.size} reachable declarations in {c.owners.size} owner modules; axioms {c.axes.toList}"
  let qparts := [`Quot.mk,`Quot.lift,`Quot.ind]
  let decls := qparts.foldl (fun m n=>m.erase n) c.cert
  let fresh := (←mkEmptyEnvironment 0).toKernelEnv
  if (fresh.find? root).isSome then throw <| IO.userError "target already present in fresh kernel"
  IO.eprintln "Replaying observed closure into empty stock kernel (trustLevel=0)."
  let finalEnv ← fresh.replay decls
  for n in (`Quot :: qparts) do
    if let some ci := c.cert[n]? then unless (finalEnv.find? n) == some ci do throw <| IO.userError s!"Quotient postcheck failed: {n}"
  unless finalEnv.find? root == some (.thmInfo t) do throw <| IO.userError "final theorem proof mismatch"
  if args == ["surface"] then
    unless finalEnv.find? density == (bank.index[density]?).map Prod.fst do
      throw <| IO.userError "strict density proof mismatch"
    IO.println s!"Replayed {density} : EAC.StrictTarget"
  IO.println s!"PASS empty stock kernel: {root}; reachable={c.cert.size}; owners={c.owners.size}; axioms={c.axes.toList}"
