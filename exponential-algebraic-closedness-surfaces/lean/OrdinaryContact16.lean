module
public import OrdinaryGlobalGate16
public import StrictOrdinaryShellFalse16
public import StrictGoodCone16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Toric16.General16 OrdLift16
/-- The original ordinary contact obligation, including low dimensions,
with the actual tropical and analytic hypotheses from Goals. -/
theorem actual_ordinaryContact : OrdinaryContact := contact_of_no_shell Shell16.ordinary_shell_impossible
theorem actual_ordinarySheet {n:ℕ}{V W:Set (Point n)}{R}{X}(surf:Surface V)(st:Strict V)(rq:Request V R)
    (fib:FiberModel V R W)(ic:InitialComponent V X)(ft:FiberTest W X):OrdinarySheet W X:=
  actual_ordinaryContact surf st rq fib ic (actual_goodCone surf st rq fib ic ft)
/-- Same input, with an actual analytic punctured chart in the physical
additive projection and the open imaginary contact patch in the same chart. -/
theorem actual_ordinaryLift {n:ℕ}{V W:Set (Point n)}{R}{X}(surf:Surface V)(st:Strict V)(rq:Request V R)
    (fib:FiberModel V R W)(ic:InitialComponent V X)(ft:FiberTest W X):Nonempty (OrdinaryLift V W X):=
  ordinary_lift surf ic (actual_ordinarySheet surf st rq fib ic ft)
end EAC.ResultI.StrictCone.Newton16
end
