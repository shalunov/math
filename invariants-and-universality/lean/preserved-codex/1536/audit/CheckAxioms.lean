import Lean
import PID.BoundedBaer
import PID.Cyclic
import PID.Pivot
import PID.FractionBasic
import PID.SmithSequence
import PID.BoundedLayer
import PID.Word
import PID.Exhaust
import PID.FractionSocle
import PID.Smith
import PID.Bounded
import PID.Fraction
import PID.SmithClosure
import PID.SmithGlue
import PID.SmithPP
import PID.Types
import PID.Stages
import PID.FractionCogenerator
import PID.SmithStages
import PID.SmithCompactness
import PID.Binary
import PID.Lower
import PID.SmithAggregate
import PID.FractionPrimary
import PID.Return
import PID.Thread
import PID.WeakLower
import PID.FractionTorsionHull
import PID.Realize
import PID.Minimum
import PID.Weak
import PID.FractionHull
import PID.Program
import PID.Product
import PID.Single
import PID.Closed
import PID.Common
import PID.Cut
import PID.Tables
import PID.Upper
import PID.Endpoints
import PID.Variant

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  for mod in env.header.moduleNames do
    if (`PID).isPrefixOf mod then
      let some idx := env.getModuleIdx? mod
        | throwError "module index missing for {mod}"
      let names := env.header.moduleData[idx]!.constNames
      for decl in names do
        let axs ← collectAxioms decl
        for ax in axs do
          unless allowed.contains ax do
            throwError "unexpected axiom {ax} in {decl} from {mod}"
        IO.println s!"axioms {mod} {decl} {axs}"
      IO.println s!"audited {mod} {names.size}"
      total := total + names.size
  if total == 0 then throwError "no PID declarations"
  IO.println s!"axiom check passed for {total} declarations"
