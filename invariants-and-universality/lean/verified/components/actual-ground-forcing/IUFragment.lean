import IUMembership
import IUTable

/-!
# Twelve closed sentences in the membership language

The builders below construct first-order syntax before a model is supplied.
They assign de Bruijn indices by counting enclosing binders. The only
arguments of the binders are syntactic terms. Scope and the evaluation
of each generated sentence are checked independently in Lean.

The first four sentences use no pair terms. After Pairing is established,
the ordered pair abbreviation is justified by the membership definition
of the Kuratowski pair. Every separation and replacement instance is fixed.
-/

set_option autoImplicit false

namespace IUActualGroundForcing
namespace Membership

abbrev Tm := Nat → Term
abbrev Fm := Nat → Formula

def bound (k : Nat) : Tm := fun n => .var (n - (k + 1))
def pack (x y : Tm) : Tm := fun n => .pair (x n) (y n)
def equal (x y : Tm) : Fm := fun n => .eq (x n) (y n)
def member (x y : Tm) : Fm := fun n => .mem (x n) (y n)
def both (a b : Fm) : Fm := fun n => .conj (a n) (b n)
def either (a b : Fm) : Fm := fun n => .disj (a n) (b n)
def implies (a b : Fm) : Fm := fun n => .imp (a n) (b n)
def equiv (a b : Fm) : Fm := fun n => .iff (a n) (b n)
def negation (a : Fm) : Fm := fun n => .neg (a n)
def A (f : Tm → Fm) : Fm := fun n => .all (f (bound n) (n+1))
def E (f : Tm → Fm) : Fm := fun n => .ex (f (bound n) (n+1))
def Ab (t : Tm) (f : Tm → Fm) : Fm := fun n => .ball (t n) (f (bound n) (n+1))
def Eb (t : Tm) (f : Tm → Fm) : Fm := fun n => .bex (t n) (f (bound n) (n+1))

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies
local infix:20 " ⟺ₘ " => equiv

def unordered (x y z : Tm) : Fm :=
  x ∊ₘ z ∧ₘ y ∊ₘ z ∧ₘ A fun w => w ∊ₘ z ⟹ₘ w ≐ₘ x ∨ₘ w ≐ₘ y

def ordered (x y z : Tm) : Fm :=
  E fun s => E fun t => unordered x x s ∧ₘ unordered x y t ∧ₘ unordered s t z

def inProduct (x y z : Tm) : Fm :=
  E fun a => a ∊ₘ x ∧ₘ E fun b => b ∊ₘ y ∧ₘ ordered a b z

def separate (s : Tm) (φ : Tm → Fm) : Fm :=
  E fun t => A fun w => w ∊ₘ t ⟺ₘ w ∊ₘ s ∧ₘ φ w

def replaceBy (φ : Tm → Tm → Fm) : Fm :=
  A fun a =>
    (Ab a fun x => E fun y => φ x y ∧ₘ A fun z => φ x z ⟹ₘ z ≐ₘ y) ⟹ₘ
    E fun b => A fun y => y ∊ₘ b ⟺ₘ Eb a fun x => φ x y

def validGraph (c f : Tm) : Fm :=
  Ab f fun e => E fun x => E fun v => e ≐ₘ pack x v ∧ₘ
    (Ab x fun y => E fun w => pack y w ∊ₘ f) ∧ₘ
    A fun z => z ∊ₘ v ⟺ₘ Eb x fun y => E fun w => pack y w ∊ₘ f ∧ₘ
      Eb c fun p => z ≐ₘ pack w p

def covers (c x f : Tm) : Fm := validGraph c f ∧ₘ E fun v => pack x v ∊ₘ f

def leastGraph (c x f : Tm) : Fm :=
  covers c x f ∧ₘ A fun h => covers c x h ⟹ₘ Ab f fun e => e ∊ₘ h

def side (c o r p a b : Tm) : Fm :=
  A fun x => Ab c fun i => pack x i ∊ₘ a ⟹ₘ
    Ab c fun q => pack q p ∊ₘ o ⟹ₘ pack q i ∊ₘ o ⟹ₘ
    Ab c fun w => pack w q ∊ₘ o ⟹ₘ
    Eb c fun s => E fun y => Eb c fun t =>
      pack s w ∊ₘ o ∧ₘ pack y t ∊ₘ b ∧ₘ pack s t ∊ₘ o ∧ₘ pack s (pack x y) ∊ₘ r

def post (c o r : Tm) : Fm :=
  Ab c fun p => A fun a => A fun b => pack p (pack a b) ∊ₘ r ⟹ₘ
    side c o r p a b ∧ₘ side c o r p b a

def forced (c o p a b : Tm) : Fm :=
  E fun r => post c o r ∧ₘ pack p (pack a b) ∊ₘ r

def certified (c o d z : Tm) : Fm :=
  Eb c fun p => Eb d fun a => Eb d fun b =>
    z ≐ₘ pack p (pack a b) ∧ₘ forced c o p a b

def witness (c o p a b : Tm) : Fm :=
  E fun x => Eb c fun r => pack x r ∊ₘ b ∧ₘ pack p r ∊ₘ o ∧ₘ forced c o p a x

def failure (c o p a b : Tm) : Fm :=
  E fun x => Eb c fun r => pack x r ∊ₘ a ∧ₘ pack p r ∊ₘ o ∧ₘ
    Ab c fun q => pack q p ∊ₘ o ⟹ₘ negation (witness c o q x b)

def decidesWitness (c o a b p : Tm) : Fm :=
  witness c o p a b ∨ₘ Ab c fun q => pack q p ∊ₘ o ⟹ₘ negation (witness c o q a b)

def decidesEq (c o a b p : Tm) : Fm :=
  forced c o p a b ∨ₘ failure c o p a b ∨ₘ failure c o p b a

def forcesMem (c o p a b : Tm) : Fm :=
  Ab c fun q => pack q p ∊ₘ o ⟹ₘ Eb c fun s => pack s q ∊ₘ o ∧ₘ witness c o s a b

def table (c o f b z : Tm) : Fm :=
  Eb c fun p => Eb c fun q => z ≐ₘ pack p q ∧ₘ
    E fun w => pack p w ∊ₘ f ∧ₘ forcesMem c o q w b

inductive Clause where
  | pairing | unions | power | productSep
  | graphs | values | flipped | domain
  | certificates | sepWitness | sepEq | sepTable

def Clause.code : Clause → Formula
  | .pairing => (A fun x => A fun y => E fun z => unordered x y z) 0
  | .unions => (A fun x => E fun y => A fun w =>
      w ∊ₘ y ⟺ₘ E fun t => t ∊ₘ x ∧ₘ w ∊ₘ t) 0
  | .power => (A fun x => E fun y => A fun w =>
      w ∊ₘ y ⟺ₘ A fun t => t ∊ₘ w ⟹ₘ t ∊ₘ x) 0
  | .productSep => (A fun x => A fun y => A fun s => separate s (inProduct x y)) 0
  | .graphs => (A fun c => replaceBy (leastGraph c)) 0
  | .values => (A fun f => replaceBy fun x v => pack x v ∊ₘ f) 0
  | .flipped => (A fun f => replaceBy fun x z => E fun v => pack x v ∊ₘ f ∧ₘ z ≐ₘ pack v x) 0
  | .domain => (replaceBy fun e x => E fun v => e ≐ₘ pack x v) 0
  | .certificates => (A fun c => A fun o => A fun d => A fun s => separate s (certified c o d)) 0
  | .sepWitness => (A fun c => A fun o => A fun a => A fun b => separate c (decidesWitness c o a b)) 0
  | .sepEq => (A fun c => A fun o => A fun a => A fun b => separate c (decidesEq c o a b)) 0
  | .sepTable => (A fun s => A fun c => A fun o => A fun f => A fun b => separate s (table c o f b)) 0

theorem Clause.closed (c : Clause) : c.code.Scoped 0 := by
  cases c <;> decide

end Membership

open IUActualGroundForcing.Membership

universe u

/-- Satisfaction uses the pure membership interpretation, with no external
functions, table predicates, ranks or assignments as model parameters. -/
def ModelsGround (M : ZFSet.{u}) : Prop :=
  ∀ c : Clause, c.code.Realize M []

variable {M : ZFSet.{u}} (P : InternalForcing M) (hM : ModelsGround M)

include P hM

theorem ModelsGround.base : BaseFragment M where
  pairing := (pure_iff P _ Clause.pairing.closed (by decide)).mp (hM .pairing)
  unions := (pure_iff P _ Clause.unions.closed (by decide)).mp (hM .unions)
  power := (pure_iff P _ Clause.power.closed (by decide)).mp (hM .power)
  productSep := (pure_iff P _ Clause.productSep.closed (by decide)).mp (hM .productSep)

theorem ModelsGround.eval (c : Clause) : c.code.eval M [] :=
  (realize_iff P (hM.base P) c.code c.closed).mp (hM c)

theorem ModelsGround.checkFragment : CheckFragment M where
  toGroundBase := groundBase P (hM.base P)
  graphs := hM.eval P .graphs
  values := hM.eval P .values
  flipped := hM.eval P .flipped
  domain := hM.eval P .domain

theorem ModelsGround.eqFragment : EqFragment M where
  toCheckFragment := hM.checkFragment P
  certificates := hM.eval P .certificates

theorem ModelsGround.decisionFragment : DecisionFragment M where
  toEqFragment := hM.eqFragment P
  sepWitness := hM.eval P .sepWitness
  sepEq := hM.eval P .sepEq

theorem ModelsGround.tableFragment : TableFragment M where
  toDecisionFragment := hM.decisionFragment P
  sepTable := hM.eval P .sepTable

end IUActualGroundForcing
