import IU823LogicFO
import Lean
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}

theorem V.root (M : Model.{u}) : V (base M) (fun x => x) := V.var (.inl rfl)
theorem D.notEq {X : Type u} {u v : Γ → X}
    (h : D A (fun a => u a = v a)) : D A (fun a => u a ≠ v a) := h.neg

open Lean Elab Tactic Meta in
elab "prem" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some ctx := tgt.getAppArgs[tgt.getAppNumArgs-2]? | failure
  let mut cur := ctx
  let mut lvl := 0
  let mut candidates : Array Expr := #[]
  while cur.isAppOf ``Ctx.up do
    let a := cur.appArg!
    if tgt.isAppOf ``V then
      let mut pr ← mkAppM ``V.last #[a]
      for _ in [:lvl] do pr ← mkAppM ``V.up #[pr]
      candidates := candidates.push pr
    lvl := lvl+1
    cur := a
  if cur.isAppOf ``base && tgt.isAppOf ``V then
    let mut pr ← mkAppM ``V.root #[cur.appArg!]
    for _ in [:lvl] do pr ← mkAppM ``V.up #[pr]
    candidates := candidates.push pr
  for l in ← getLCtx do
    if l.isImplementationDetail then continue
    let ty := l.type
    if ty.getAppFn != tgt.getAppFn then continue
    if ty.getAppNumArgs < 2 then continue
    let mut pr := l.toExpr
    let mut ch := ctx
    for _ in [:lvl+1] do
      if ty.getAppArgs[ty.getAppNumArgs-2]! == ch then
        candidates := candidates.push pr
        break
      if !ch.isAppOf ``Ctx.up then break
      ch := ch.appArg!
      pr ← mkAppM (if ty.isAppOf ``V then ``V.up else if ty.isAppOf ``Num then ``Num.up else ``D.up) #[pr]
  for pr in candidates do
    if ← isDefEq tgt (← inferType pr) then
      goal.assign pr
      replaceMainGoal []
      return
  failure

syntax "fo1" : tactic
macro_rules
  | `(tactic| fo1) => `(tactic| first
    | with_reducible apply D.and | with_reducible apply D.or | with_reducible apply D.iff | with_reducible apply D.notEq | with_reducible apply D.neg
    | with_reducible apply D.imp | with_reducible apply D.allN | with_reducible apply D.all | with_reducible apply D.exN | with_reducible apply D.ex
    | with_reducible apply Num.eq | with_reducible apply Num.lt | with_reducible apply Num.le
    | with_reducible apply V.eq | with_reducible apply V.mem | with_reducible apply V.const | with_reducible apply Num.const | prem
    | with_reducible apply Num.norm | with_reducible apply Num.val | with_reducible apply Num.s
    | with_reducible apply Num.v | with_reducible apply V.ord | with_reducible apply V.pair | with_reducible apply V.rd | with_reducible apply V.su)

macro "fo" : tactic => `(tactic| repeat' fo1)
end IU823FO
