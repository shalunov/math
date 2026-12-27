import IU631Omega

open IU823
open ZFSet (pair)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631
open scoped Classical
set_option maxHeartbeats 1000000
universe u v
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β} {n : ℕ}

variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ M} {b : Tag κ → ℕ} {w : U}

/-- No internal injection from the ordinal into any proper initial segment. -/
def InitialIn (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) : Prop :=
  ∀ μ < κ, ∀ e : Tag κ → Tag κ, V (K Z h) (fun x => (K Z h).c (e x)) →
    (∀ x, (e x).val < μ) → ¬ Function.Injective e

theorem uncountable (i : InitialIn Z h) (l : omega < κ) : UncountableIn (K Z h) := by
  intro k hk inj
  let e := fun x => (⟨k x,(Ordinal.natCast_lt_omega0 _).trans l⟩ : Tag κ)
  apply i omega l e hk.v (fun x => Ordinal.natCast_lt_omega0 _)
  intro a c eq
  exact inj (IU1082.nat_injective (congrArg (fun x : Tag κ => x.val.toZFSet) eq))

def CofinalOmega (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) :=
  ∃ e : ℕ → Tag κ, V (N Z) (fun i => (K Z h).c (e i)) ∧ ∀ a, ∃ i, a ≤ e i

def Intervals (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) (b : Tag κ → ℕ) :=
  Num (K Z h) b ∧
  (∀ a x c, a ≤ x → x ≤ c → b a = b c → b a = b x) ∧
  ∀ i, ∃ c : Tag κ, ∀ a, b a = i → a < c

inductive Case (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) (n : ℕ) (b : Tag κ → ℕ) : Prop
  | countable (size : κ = omega) (single : ∀ a, b a = 0)
  | high (size : omega < κ) (cof : ¬ CofinalOmega Z h) (single : ∀ a, b a = 0)
  | low (size : omega < κ) (cof : CofinalOmega Z h) (arity : n = 3) (part : Intervals Z h b)

/-- Statement for auditing scope. This definition asserts no proof. -/
def ProductsSpec : Prop :=
  ∀ (M : U) (Z : TransitiveZF M), AD M →
  ∀ (κ : Ordinal.{0}) (h : κ.toZFSet ∈ M), InitialIn Z h →
  ∀ (n : ℕ), 3 ≤ n → ∀ b : Tag κ → ℕ, Case Z h n b →
    ((∃ w, Witness (X Z h) n (graph (X Z h)) w) ↔ ∃ f, Criterion Z h n b f) ∧
    ((∃ f, Criterion Z h n b f) → ∃ g, Witness (X Z h) n (bag (X Z h)) g)

theorem oneBlockNecessity (Z : TransitiveZF M) (h : κ.toZFSet ∈ M)
    (l : omega ≤ κ) (hn : 3 ≤ n) (hw : Witness (X Z h) n (graph (X Z h)) w) :
    ∃ f, Criterion Z h n (fun _ => 0) f := by
  let u := fun j : ℕ => (⟨j,(Ordinal.natCast_lt_omega0 _).trans_le l⟩ : Tag κ)
  have inj : Function.Injective u := fun _ _ e =>
    IU1082.nat_injective (congrArg (fun x : Tag κ => x.val.toZFSet) e)
  have : Infinite (Tag κ) := Infinite.of_injective u inj
  exact singleNecessity Z h hn hw
end IU631
