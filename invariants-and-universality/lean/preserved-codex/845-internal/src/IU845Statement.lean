import IU845Model

/-!
Membership-language definitions for the zero–one criterion and the exact
positive-part dependency. All arithmetical objects, probability graphs,
Borel sets and tests are objects of the same structure.
-/
namespace IU845
universe u
variable {M : Type u} [L.Structure M]

/- Rational parameters are pairs a/b of internal naturals with a < b.
An element of [0,1] is its rounded lower cut on those parameters.
The empty set codes zero and the entire parameter set codes one. -/
def Frac (w p : M) :=
  ∃ a b, a ∈ₘ w ∧ b ∈ₘ w ∧ a ∈ₘ b ∧ OP a b p
def Mul (w a b n : M) := n ∈ₘ w ∧ ∃ p, Product a b p ∧ Equinum p n
def Add (w a b n : M) := n ∈ₘ w ∧ ∃ x y,
  Disjoint x y ∧ Union x y n ∧ Equinum a x ∧ Equinum b y
def Smaller (w a b c d : M) :=
  ∃ l r, Mul w a d l ∧ Mul w c b r ∧ l ∈ₘ r
def Below (w p a b : M) := ∃ i j, OP i j p ∧ Smaller w i j a b
def Less (w p q : M) := ∃ i j, OP i j q ∧ Below w p i j
def UnitCut (w a : M) :=
  (∀ p, p ∈ₘ a → Frac w p) ∧
  ∀ p, Frac w p → (p ∈ₘ a ↔ ∃ q, q ∈ₘ a ∧ Less w p q)
def FractionValue (w a b x : M) := ∀ p, p ∈ₘ x ↔ Frac w p ∧ Below w p a b
def One (w o : M) := ∀ p, p ∈ₘ o ↔ Frac w p
def SumFrac (w p q a b : M) :=
  ∃ i j k l v t, OP i j p ∧ OP k l q ∧ Mul w i l v ∧ Mul w k j t ∧
    Add w v t a ∧ Mul w j l b
def CutSum (w x y z : M) :=
  (EmptySet x ∧ y = z) ∨ (EmptySet y ∧ x = z) ∨
  (¬EmptySet x ∧ ¬EmptySet y ∧ ¬EmptySet z ∧ Sub x z ∧ Sub y z ∧
  (∀ p q, p ∈ₘ x → q ∈ₘ y → ∀ a b, SumFrac w p q a b → a ∈ₘ b) ∧
  (∀ p, p ∈ₘ z ↔ Frac w p ∧
    ∃ q r a b, q ∈ₘ x ∧ r ∈ₘ y ∧ SumFrac w q r a b ∧ Below w p a b))

/- For a finite measure, additivity and continuity at the empty set
are the countable additivity criterion. The sequences here belong to M. -/
def Decreasing (s : M) :=
  ∀ i j A B, i ∈ₘ j → At s i A → At s j B → Sub B A
def Vanishes (s : M) := ∀ x, ∃ i A, At s i A ∧ ¬ x ∈ₘ A
def ContinuousAtEmpty (w μ : M) (D : M → Prop) :=
  ∀ s, Graph s (fun i => i ∈ₘ w) D → Decreasing s → Vanishes s →
    ∀ p, Frac w p → (∃ a b, OP a b p ∧ ¬ EmptySet a) → ∃ i A v, At s i A ∧ At μ A v ∧ ¬ p ∈ₘ v
def FiniteLaw (w μ : M) (D : M → Prop) :=
  Graph μ D (UnitCut w) ∧
  (∀ A v, EmptySet A → At μ A v → EmptySet v) ∧
  (∀ A B T a b t, Disjoint A B → Union A B T →
    At μ A a → At μ B b → At μ T t → CutSum w a b t) ∧
  ContinuousAtEmpty w μ D
def Probability (w o X μ : M) (D : M → Prop) := FiniteLaw w μ D ∧ At μ X o

def MatchBits (n r t : M) := ∀ i, i ∈ₘ n → (i ∈ₘ r ↔ i ∈ₘ t)
def Cylinder (C n r A : M) := ∀ t, t ∈ₘ A ↔ t ∈ₘ C ∧ MatchBits n r t
def Sigma (w C S : M) :=
  (∀ A, A ∈ₘ S → Sub A C) ∧ C ∈ₘ S ∧
  (∀ A B, A ∈ₘ S → Diff C A B → B ∈ₘ S) ∧
  (∀ f B, MapOn w S f → (∀ x, x ∈ₘ B ↔ ∃ i A, At f i A ∧ x ∈ₘ A) → B ∈ₘ S)
def Borel (w C A : M) := Sub A C ∧ ∀ S, Sigma w C S →
  (∀ n r B, n ∈ₘ w → r ∈ₘ C → Cylinder C n r B → B ∈ₘ S) → A ∈ₘ S
def Fair (w C o coin : M) :=
  Probability w o C coin (Borel w C) ∧
  ∀ n, n ∈ₘ w → ∃ p d one z b, Power n p ∧ d ∈ₘ w ∧ Equinum p d ∧
    EmptySet z ∧ Succ z one ∧ FractionValue w one d b ∧
    ∀ r B, r ∈ₘ C → Cylinder C n r B → At coin B b
def Completed (w C μ A v : M) := Sub A C ∧ ∃ B D,
  Borel w C B ∧ Borel w C D ∧ Sub B A ∧ Sub A D ∧ At μ B v ∧ At μ D v
def Null (w C μ z : M) (P : M → Prop) :=
  ∃ B, Borel w C B ∧ At μ B z ∧ ∀ r, r ∈ₘ C → P r → r ∈ₘ B
def Pre (C q A S : M) :=
  ∀ r, r ∈ₘ S ↔ r ∈ₘ C ∧ ∃ y, At q r y ∧ y ∈ₘ A
def Represents (w C Y q ρ τ : M) :=
  FiniteLaw w ρ (Borel w C) ∧ FiniteLaw w τ (fun A => Sub A Y) ∧
  ∀ A, Sub A Y → ∃ S v, Pre C q A S ∧ Completed w C ρ S v ∧ At τ A v

def Indicator (z o Y U τ : M) :=
  Graph τ (fun A => Sub A Y) (fun v => v = z ∨ v = o) ∧
  ∀ A, Sub A Y → ∀ v, At τ A v ↔ (A ∈ₘ U ∧ v = o) ∨ (¬ A ∈ₘ U ∧ v = z)
def Represented (w C o Y q τ : M) :=
  ∃ ρ, Represents w C Y q ρ τ ∧ At ρ C o

def Relation (C Y H : M) := ∀ p, p ∈ₘ H → ∃ r y, r ∈ₘ C ∧ y ∈ₘ Y ∧ OP r y p
def Row (Y H r A : M) := ∀ y, y ∈ₘ A ↔ y ∈ₘ Y ∧ At H r y
def InRows (Y U H r : M) := ∃ A, Row Y H r A ∧ A ∈ₘ U
def Commutes (w C coin z Y U : M) :=
  ∀ H, Relation C Y H → ∃ G, G ∈ₘ U ∧
    ∀ y, y ∈ₘ G → Null w C coin z (fun r => ¬ (At H r y ↔ InRows Y U H r))

def OpenSquare (w C H : M) := Relation C C H ∧
  ∀ r t, r ∈ₘ C → t ∈ₘ C → At H r t →
    ∃ n, n ∈ₘ w ∧ ∀ a b, a ∈ₘ C → b ∈ₘ C →
      MatchBits n r a → MatchBits n t b → At H a b
def Level (w C coin n H : M) := OpenSquare w C H ∧
  ∀ t, t ∈ₘ C → ∃ S v r B b,
    (∀ x, x ∈ₘ S ↔ x ∈ₘ C ∧ At H x t) ∧ At coin S v ∧
    r ∈ₘ C ∧ Cylinder C n r B ∧ At coin B b ∧ Sub v b
/-- Levels start at 1, as in the manuscript. Budget is the fair weight
of a cylinder of the matching length. -/
def Test (w C coin z N : M) := Relation C C N ∧ ∃ f,
  Graph f (fun n => n ∈ₘ w ∧ n ≠ z) (OpenSquare w C) ∧
  (∀ n H, At f n H → Level w C coin n H) ∧
  ∀ r t, r ∈ₘ C → t ∈ₘ C → (At N r t ↔ ∀ n H, At f n H → At H r t)
def Hits (C q N r y : M) := ∃ t, t ∈ₘ C ∧ At N r t ∧ At q t y
def HitImage (C Y q N r A : M) :=
  ∀ y, y ∈ₘ A ↔ y ∈ₘ Y ∧ Hits C q N r y
def Score (C Y q τ N r v : M) := ∃ A, HitImage C Y q N r A ∧ At τ A v
def RawZero (w C coin z Y q τ : M) :=
  ∀ N, Test w C coin z N → Null w C coin z (fun r => ¬ Score C Y q τ N r z)

/-- Actual integral of a zero–one simple function, evaluated on its completed
one-level set. The integrand is an internal graph on C. -/
def Integral01 (w C coin z o f v : M) :=
  Graph f (fun r => r ∈ₘ C) (fun t => t = z ∨ t = o) ∧
  ∃ S, (∀ r, r ∈ₘ S ↔ r ∈ₘ C ∧ At f r o) ∧ Completed w C coin S v
def ExpectedZero (w C coin z o Y q τ : M) :=
  ∀ N, Test w C coin z N → ∃ f,
    (∀ r, r ∈ₘ C → ∀ v, At f r v ↔ Score C Y q τ N r v) ∧ Integral01 w C coin z o f z

/-- The positive-part result required from §8.4.4, with the actual sublaw
and Borel representative in the same model. This is a goal, not an axiom. -/
def PositivePart (w C z o Y q τ : M) :=
  ∃ σ ρ m, Represents w C Y q ρ σ ∧ At σ Y m ∧ m ≠ z ∧ Sub m o ∧
    ∀ A a b, Sub A Y → At σ A a → At τ A b → Sub a b

def Scope (w C coin z o Y q : M) :=
  Omega w ∧ AD w ∧ Power w C ∧ EmptySet z ∧ One w o ∧ Fair w C o coin ∧
    QuotientMap w C Y q

def Receiver844 (M : Type u) [L.Structure M] : Prop :=
  ZF M → ∀ w C coin z o Y q τ : M, Scope w C coin z o Y q →
    Probability w o Y τ (fun A => Sub A Y) → RawZero w C coin z Y q τ →
    PositivePart w C z o Y q τ

/-- Whole printed goal, intentionally independent of any hypothesized receiver. -/
def ZeroOne845 (M : Type u) [L.Structure M] : Prop :=
  ZF M → ∀ w C coin z o Y q U : M, Scope w C coin z o Y q → UF Y U →
    Complete w Y U ∧ ∃ τ, Indicator z o Y U τ ∧ Probability w o Y τ (fun A => Sub A Y) ∧
      (Represented w C o Y q τ ↔ Commutes w C coin z Y U) ∧
      (Represented w C o Y q τ ↔ ExpectedZero w C coin z o Y q τ)

#check ZeroOne845
#check Receiver844
end IU845
