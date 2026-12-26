import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Definability

/-!
Pure membership semantics. Every quantified object in the set-theoretic
definitions is an element of the given structure. Neither well-foundedness
of the external relation nor correctness of the model's omega is assumed.
-/
namespace IU845
open FirstOrder FirstOrder.Language
universe u

inductive Sym : ℕ → Type
  | mem : Sym 2

def L : FirstOrder.Language := ⟨fun _ => Empty, Sym⟩

variable {M : Type u} [L.Structure M]

def E (x y : M) : Prop :=
  Structure.RelMap (L := L) (Sym.mem : L.Relations 2) ![x, y]

scoped infix:50 " ∈ₘ " => IU845.E

def Sub (a b : M) := ∀ x, x ∈ₘ a → x ∈ₘ b
def EmptySet (a : M) := ∀ x, ¬ x ∈ₘ a
def Pair (a b c : M) := ∀ x, x ∈ₘ c ↔ x = a ∨ x = b
def Power (a p : M) := ∀ x, x ∈ₘ p ↔ Sub x a
def Succ (a b : M) := ∀ x, x ∈ₘ b ↔ x ∈ₘ a ∨ x = a
def InductiveSet (a : M) := (∃ z, EmptySet z ∧ z ∈ₘ a) ∧
  ∀ x, x ∈ₘ a → ∃ y, Succ x y ∧ y ∈ₘ a
def Omega (w : M) := InductiveSet w ∧ ∀ a, InductiveSet a → Sub w a

/-- ZF schemas range over exactly the relations definable by formulas of
the membership language with parameters, in the given structure. -/
structure ZF (M : Type u) [L.Structure M] : Prop where
  ext : ∀ a b : M, (∀ x, x ∈ₘ a ↔ x ∈ₘ b) → a = b
  empty : ∃ z : M, EmptySet z
  pair : ∀ a b : M, ∃ c, Pair a b c
  union : ∀ a : M, ∃ b, ∀ x, x ∈ₘ b ↔ ∃ y, y ∈ₘ a ∧ x ∈ₘ y
  power : ∀ a : M, ∃ p, Power a p
  infinity : ∃ a : M, InductiveSet a
  regular : ∀ a : M, (∃ x, x ∈ₘ a) → ∃ y, y ∈ₘ a ∧ ∀ z, z ∈ₘ y → ¬ z ∈ₘ a
  sep : ∀ (a : M) (P : M → Prop), (Set.univ : Set M).Definable₁ L {x | P x} →
    ∃ b, ∀ x, x ∈ₘ b ↔ x ∈ₘ a ∧ P x
  repl : ∀ (a : M) (P : M → M → Prop),
    (Set.univ : Set M).Definable₂ L {p | P p.1 p.2} →
    (∀ x, x ∈ₘ a → ∃! y, P x y) → ∃ b, ∀ y, y ∈ₘ b ↔ ∃ x, x ∈ₘ a ∧ P x y

def OP (a b p : M) := ∃ s t, Pair a a s ∧ Pair a b t ∧ Pair s t p
def At (f a b : M) := ∃ p, p ∈ₘ f ∧ OP a b p
def Graph (f : M) (D R : M → Prop) :=
  (∀ p, p ∈ₘ f → ∃ a b, D a ∧ R b ∧ OP a b p) ∧
  (∀ a, D a → ∃! b, At f a b)
def MapOn (a b f : M) := Graph f (fun x => x ∈ₘ a) (fun y => y ∈ₘ b)
def InjectiveGraph (f : M) := ∀ a b y, At f a y → At f b y → a = b
def Onto (b f : M) := ∀ y, y ∈ₘ b → ∃ x, At f x y
def Equinum (a b : M) := ∃ f, MapOn a b f ∧ InjectiveGraph f ∧ Onto b f
def Product (a b d : M) := ∀ p, p ∈ₘ d ↔ ∃ x y, x ∈ₘ a ∧ y ∈ₘ b ∧ OP x y p
def Plays (w p : M) := MapOn w w p
def Agree (n p q : M) := ∀ i, i ∈ₘ n → ∀ m, At p i m ↔ At q i m
def SameMove (i p q : M) := ∀ m, At p i m ↔ At q i m

/-- An ordinary natural-move game, coded by its two columns of moves.
A strategy is its internal response function on complete opponent
columns. Causality restricts the answer at i to the opponent's moves
strictly before i (player I), or through i (player II). Thus these are
ordinary alternating games with perfect information, not games in
which a move can be an entire real. -/
def Strategy (w σ : M) (first : Prop) :=
  Graph σ (Plays w) (Plays w) ∧
  ∀ x y a b i, At σ x a → At σ y b → i ∈ₘ w →
    Agree i x y → (first ∨ SameMove i x y) → SameMove i a b

/-- Every internal payoff on pairs of internal sequences is covered. -/
def AD (w : M) := ∀ A : M,
  (∀ p, p ∈ₘ A → ∃ x y, Plays w x ∧ Plays w y ∧ OP x y p) →
  (∃ σ, Strategy w σ True ∧ ∀ y x, At σ y x → At A x y) ∨
  (∃ σ, Strategy w σ False ∧ ∀ x y, At σ x y → ¬ At A x y)

def Intersection (a b c : M) := ∀ x, x ∈ₘ c ↔ x ∈ₘ a ∧ x ∈ₘ b
def Diff (a b c : M) := ∀ x, x ∈ₘ c ↔ x ∈ₘ a ∧ ¬ x ∈ₘ b
def Union (a b c : M) := ∀ x, x ∈ₘ c ↔ x ∈ₘ a ∨ x ∈ₘ b
def Disjoint (a b : M) := ∀ x, x ∈ₘ a → ¬ x ∈ₘ b
def UF (Y U : M) :=
  (∀ A, A ∈ₘ U → Sub A Y) ∧ Y ∈ₘ U ∧
  (∀ A, A ∈ₘ U → ¬ EmptySet A) ∧
  (∀ A B, A ∈ₘ U → Sub A B → Sub B Y → B ∈ₘ U) ∧
  (∀ A B D, A ∈ₘ U → B ∈ₘ U → Intersection A B D → D ∈ₘ U) ∧
  (∀ A D, Sub A Y → Diff Y A D → (D ∈ₘ U ↔ ¬ A ∈ₘ U))

def Meet (Y s b : M) :=
  ∀ x, x ∈ₘ b ↔ x ∈ₘ Y ∧ ∀ i a, At s i a → x ∈ₘ a
def Complete (w Y U : M) :=
  ∀ s, MapOn w U s → ∀ b, Meet Y s b → b ∈ₘ U

def QuotientMap (w C Y q : M) := MapOn C Y q ∧ Onto Y q ∧
  ∀ y, y ∈ₘ Y → ∃ f, Graph f (fun t => t ∈ₘ C ∧ At q t y) (fun n => n ∈ₘ w) ∧
    InjectiveGraph f

end IU845
