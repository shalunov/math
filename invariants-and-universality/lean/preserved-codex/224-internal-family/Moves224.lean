import Trace224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}


abbrev F (M : Model.{u}) := N M → N M
def Num {Γ : Type u} (A : Ctx M Γ) (i : Γ → N M) := V A (fun a => (i a).v)
def Step (s : N M → N M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}, Num A i → Num A j → Num A (fun x => s (i x) (j x))

class Moves (M : Model.{u}) : Prop where
  norm {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj} :
    V A f → Num A (fun x => asN M (f x))
  succ {Γ : Type u} {A : Ctx M Γ} {f : Γ → N M} :
    Num A f → Num A (fun x => S (f x))
  left {Γ : Type u} {A : Ctx M Γ} {f : Γ → N M} :
    Num A f → Num A (fun x => lo (f x))
  right {Γ : Type u} {A : Ctx M Γ} {f : Γ → N M} :
    Num A f → Num A (fun x => hi (f x))
  pair : Step (M:=M) cp
  run {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {s : Γ → N M → N M → N M} :
    Num A i → Num A j → Num A.up.up (fun a => s a.1.1 (asN M a.1.2) (asN M a.2)) →
      Num A (fun x => iter (i x) (s x) (j x))
  graph {t : F M} : Num (base M) (fun x => t (asN M x)) → Inside t
  eval {f : F M} {s : M.obj} : Graph f s → val M s = f
  zero (b : N M) {s : N M → N M → N M} : Step s → iter b s 0 = b
  next (b : N M) {s : N M → N M → N M} : Step s → ∀ i, iter b s (S i) = s i (iter b s i)
  hist {a b c : F M} : Inside a → Inside b → Inside c → c 0 = 0 →
    (∀ i, c (S i) = cp (c i) (cp (a i) (b i))) → ∀ n, history a b n = c n
  l (a b : N M) : lo (cp a b) = a
  r (a b : N M) : hi (cp a b) = b
  ll (a b : N M) : a ≤ cp a b
  rr (a b : N M) : b ≤ cp a b
  succLt {a b : N M} : S a ≤ b ↔ a < b
  cases (n : N M) : n = 0 ∨ ∃ i, n = S i
  trans {a b c : N M} : a < b → b ≤ c → a < c
  asN (x : N M) : IU823FO.asN M x.v = x

variable [Logic M] [Moves M] {Γ : Type u} {A : Ctx M Γ}

theorem call {s : F M} (hs : Inside s) {i : Γ → N M} (h : Num A i) :
    Num A (fun a => s (i a)) := by
  obtain ⟨z,g⟩ := hs
  rw [← Moves.eval g]
  exact Moves.norm (Logic.get (Logic.fixed z) h)

omit [Moves M] in
theorem fix (n : N M) : Num A (fun _ => n) := Logic.fixed _

theorem iterIn (b : N M) {s : N M → N M → N M} (h : Step s) : Inside (iter b s) :=
  Moves.graph (Moves.run (s:=fun _ => s) (fix b) (Moves.norm Logic.root)
    (h (Moves.norm (Logic.lift (Logic.last _))) (Moves.norm (Logic.last _))))

theorem start {s : F M} (h : Inside s) : Num (base M) (fun a => s (asN M a)) :=
  call h (Moves.norm Logic.root)

macro "in224" : tactic => `(tactic| repeat' first
  | with_reducible apply Moves.succ | with_reducible apply Moves.left
  | with_reducible apply Moves.right | with_reducible apply Moves.pair
  | with_reducible assumption | (with_reducible apply start; assumption)
  | with_reducible apply fix | with_reducible apply Moves.norm
  | with_reducible apply Logic.root | with_reducible apply call)

end IU224
