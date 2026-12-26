import Laws224
import Lean.Elab.Tactic
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}

open Lean Meta Elab Tactic in
elab "place224" : tactic => liftMetaTactic fun goal => goal.withContext do
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOfArity ``V 4 do failure
  let mut ctx := ty.getAppArgs[2]!
  let mut depth := 0
  repeat
    let mut args := #[]
    if ctx.isAppOf ``Ctx.up then
      args := args.push (← mkAppM ``Logic.last #[ctx.appArg!])
    if ctx.isAppOf ``base then
      args := args.push (← mkAppOptM ``Logic.root #[some ctx.appArg!, none])
    for h in ← getLCtx do
      if h.type.isAppOfArity ``V 4 && h.type.getAppArgs[2]! == ctx then
        args := args.push h.toExpr
    for a in args do
      let mut pf := a
      for _ in [:depth] do pf ← mkAppM ``Logic.lift #[pf]
      if ← isDefEq (← inferType pf) ty then
        goal.assign pf
        return []
    unless ctx.isAppOf ``Ctx.up do failure
    ctx := ctx.appArg!
    depth := depth+1
  failure

macro "code224" : tactic => `(tactic| (cell224 <;> place224))

def onSet (M : Model.{u}) (X : M.obj) (P : M.obj → Prop) :=
  pick M.empty fun b => ∀ x, M.mem x b ↔ M.mem x X ∧ P x

def graph (M : Model.{u}) (X : M.obj) (f : M.obj → M.obj) :=
  pick M.empty fun b => ∀ t, M.mem t b ↔ ∃ x, M.mem x X ∧ t = M.ordered x (f x)

theorem unique {X : Type u} {b : X} {P : X → Prop}
    (ex : ∃ a, P a) (un : ∀ a b, P a → P b → a = b) : P (pick b P) := by
  unfold pick
  obtain ⟨a,ha⟩ := ex
  split
  · exact (by assumption : ∃ x, P x ∧ ∀ z, P z → z = x).choose_spec.1
  · exact False.elim (by apply ‹¬ ∃ x, P x ∧ ∀ z, P z → z = x›; exact ⟨a,ha,fun z h => un z a h ha⟩)

variable [Logic M]

theorem on_iff (X : M.obj) {p : M.obj → Prop} (d : D (base M) p) (x : M.obj) :
    M.mem x (onSet M X p) ↔ M.mem x X ∧ p x :=
  unique (Logic.sep X d) (fun s t h k => M.ext s t fun z => (h z).trans (k z).symm) x

theorem graph_iff (X : M.obj) {f : M.obj → M.obj} (h : V (base M) f) (t : M.obj) :
    M.mem t (graph M X f) ↔ ∃ x, M.mem x X ∧ t = M.ordered x (f x) :=
  unique (Logic.img X (Logic.pair Logic.root h))
    (fun s t h k => M.ext s t fun z => (h z).trans (k z).symm) t

theorem lookup {X x : M.obj} {f : M.obj → M.obj} (h : V (base M) f) (hx : M.mem x X) :
    read M (graph M X f) x = f x := by
  have e (y) : M.atPair (graph M X f) x y ↔ y = f x := by
    rw [Sets.atPair, graph_iff _ h]
    exact ⟨fun ⟨_,_,u⟩ => (Logic.op u).2.trans (congrArg f (Logic.op u).1.symm),
      fun hy => ⟨x,hx,by rw [hy]⟩⟩
  exact (e _).mp (unique (P := M.atPair (graph M X f) x) ⟨_,(e _).mpr rfl⟩
    fun _ _ p q => ((e _).mp p).trans ((e _).mp q).symm)

end IU224
