import IU823Def
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}

class Logic (M : Model.{u}) : Prop where
  sep (a : M.obj) {p : M.obj → Prop} : D (base M) p →
    ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ p x
  img (a : M.obj) {f : M.obj → M.obj} : V (base M) f →
    ∃ b, ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ y = f x
  op {a b c d : M.obj} : M.ordered a b = M.ordered c d → a = c ∧ b = d
  root : V (base M) (fun x => x)
  last {Γ : Type u} (A : Ctx M Γ) : V A.up Prod.snd
  fixed {Γ : Type u} {A : Ctx M Γ} (c : M.obj) : V A (fun _ => c)
  lift {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj} : V A f → V A.up (fun a => f a.1)
  pair {Γ : Type u} {A : Ctx M Γ} {f g : Γ → M.obj} :
    V A f → V A g → V A (fun a => M.ordered (f a) (g a))
  get {Γ : Type u} {A : Ctx M Γ} {f g : Γ → M.obj} :
    V A f → V A g → V A (fun a => read M (f a) (g a))
  eq {Γ : Type u} {A : Ctx M Γ} {f g : Γ → M.obj} :
    V A f → V A g → D A (fun a => f a = g a)
  mem {Γ : Type u} {A : Ctx M Γ} {f g : Γ → M.obj} :
    V A f → V A g → D A (fun a => M.mem (f a) (g a))
  both {Γ : Type u} {A : Ctx M Γ} {p q : Γ → Prop} :
    D A p → D A q → D A (fun a => p a ∧ q a)
  iff {Γ : Type u} {A : Ctx M Γ} {p q : Γ → Prop} :
    D A p → D A q → D A (fun a => p a ↔ q a)
  neg {Γ : Type u} {A : Ctx M Γ} {p : Γ → Prop} :
    D A p → D A (fun a => ¬ p a)
  imp {Γ : Type u} {A : Ctx M Γ} {p q : Γ → Prop} :
    D A p → D A q → D A (fun a => p a → q a)
  ex {Γ : Type u} {A : Ctx M Γ} {r : Γ → M.obj → Prop} :
    D A.up (fun a => r a.1 a.2) → D A (fun a => ∃ x, r a x)
  all {Γ : Type u} {A : Ctx M Γ} {r : Γ → M.obj → Prop} :
    D A.up (fun a => r a.1 a.2) → D A (fun a => ∀ x, r a x)
  sel {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj} {r : Γ → M.obj → Prop} :
    V A f → D A.up (fun a => r a.1 a.2) → V A (fun a => pick (f a) (r a))
  branch {Γ : Type u} {A : Ctx M Γ} {p : Γ → Prop} {f g : Γ → M.obj} :
    D A p → V A f → V A g → V A (fun a => if p a then f a else g a)
  split (a b : N M) : a ≤ b ∨ b < a

class Computation (M : Model.{u}) : Prop where
  eq (x y : Real M) : degree x = degree y ↔ TLe x y ∧ TLe y x
  trans {x y z : Real M} : TLe x y → TLe y z → TLe x z
  spec (x : Real M) : Degree x (degree x)
  lower (x y : Real M) : TLe x (join x y)
  upper (x y : Real M) : TLe y (join x y)
  sup {x y z : Real M} : TLe x z → TLe y z → TLe (join x y) z
  deg {Γ : Type u} {A : Ctx M Γ} {f : Γ → Real M} :
    V A (fun a => (f a).v) → V A (fun a => degree (f a))
  le {Γ : Type u} {A : Ctx M Γ} {f g : Γ → Real M} :
    V A (fun a => (f a).v) → V A (fun a => (g a).v) → D A (fun a => TLe (f a) (g a))

macro "cell224" : tactic => `(tactic| repeat' first
  | with_reducible apply Logic.both | with_reducible apply Logic.iff
  | with_reducible apply Logic.neg | with_reducible apply Logic.imp
  | with_reducible apply Logic.all | with_reducible apply Logic.ex
  | with_reducible apply Logic.eq | with_reducible apply Logic.mem
  | with_reducible apply Logic.fixed | with_reducible apply Logic.last
  | with_reducible apply Logic.root | with_reducible apply Logic.pair
  | with_reducible apply Logic.get | with_reducible assumption
  | with_reducible apply Logic.lift)

end IU224
