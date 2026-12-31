import Directed.Unpack
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

open RR.Internal.Cubical
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic rankPC)

open IU8114.Finite RR.Internal.Representation
variable {p₁ q₁ l₁ : Fn M} {e₁ e₂ e₃ : N M}

/- Retain the actual witness in a stock Yu compiler certificate.
The result is an ordinary proof term checked against its stronger type. -/
open Lean Meta Elab Tactic in
def specializeCertificate (n : Name) : TacticM Unit := withMainContext do
  let info ← getConstInfo n
  let some body := info.value? true | throwError "missing certificate"
  let proof ← lambdaTelescope body fun xs raw => do
    let b ← zetaReduce raw false true true
    unless b.isAppOfArity ``Exists.intro 4 do throwError "unrecognized certificate"
    mkLambdaFVars xs b.appArg!
  let t ← inferType proof
  let target ← getMainTarget
  let .forallE .. := target | throwError "expected abstraction"
  let .forallE .. := t | throwError "expected certificate"
  unless ← isDefEq t target do throwError "unexpected opcode"
  closeMainGoal `specializeCertificate proof

theorem exact_base : ∀ {M : Model.{u}} {x : Real M} {e : N M} {p : Fn M},
    (∀ t i y, Rule x t e i y ↔ y = p i) → Implements x e p := by
  run_tac specializeCertificate ``IU8114.Finite.baseCode

theorem exact_unary : ∀ {M : Model.{u}} {X : Real M} {p : Fn M} {a : N M},
    Implements X a p → ∀ (g : Fn M) {c : N M},
    (∀ t i y, Rule X t c i y ↔ ∃ v, Finite.Row t a i v ∧ y = g v) →
    Implements X c (fun i => g (p i)) := by
  run_tac specializeCertificate ``IU8114.Finite.unary

theorem exact_pair : ∀ {M : Model.{u}} {X : Real M} {p q : Fn M} {a b : N M},
    Implements X a p → Implements X b q →
    Implements X (Finite.pair a b) (fun i => cp (p i) (q i)) := by
  run_tac specializeCertificate ``IU8114.Finite.pair_code

theorem exact_branch : ∀ {M : Model.{u}} {X : Real M} {p q l : Fn M} {a b c : N M},
    Implements X a p → Implements X b q → Implements X c l →
    Implements X (Finite.branch a b c) (fun i => if p i = 0 then q i else l i) := by
  run_tac specializeCertificate ``IU8114.Finite.branch_code

theorem exact_search : ∀ {M : Model.{u}} {X : Real M} {p q : Fn M} {a : N M},
    Implements X a p → (∀ i, p (cp i (q i)) = 0 ∧ ∀ j, j < q i → p (cp i j) ≠ 0) →
    Implements X (search a) q := by
  run_tac specializeCertificate ``IU8114.Finite.search_code

theorem exact_rec : ∀ {M : Model.{u}} {X : Real M} {p q : Fn M} {a b : N M},
    Implements X a p → Implements X b q → Inside (recValue p q) → Inside q →
    Implements X (prec a b) (recValue p q) := by
  run_tac specializeCertificate ``IU8114.Finite.rec_code

end Product

end Directed
