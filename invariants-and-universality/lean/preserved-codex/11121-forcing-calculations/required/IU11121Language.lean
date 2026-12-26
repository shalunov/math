import CohenModel

/-! §11.12.1. Internal probability spaces. All object quantifiers are over
the same possibly ill-founded membership structure. In particular a sequence
is a graph on *its* omega and a finite list can have nonstandard length.
Values are nonnegative finite Dedekind cuts on pairs (numerator, denominator).
We keep zero out of each cut, so zero is literally the empty set. -/
namespace IU11121
open IU16410
universe u
variable (M : Sets.{u})

def ProdSet (x y p : M.obj) : Prop :=
  ∀ t, M.mem t p ↔ ∃ a b, M.mem a x ∧ M.mem b y ∧ t = M.ordered a b

def UnionOf (x y z : M.obj) : Prop :=
  ∀ t, M.mem t z ↔ M.mem t x ∨ M.mem t y

def Diff (x y z : M.obj) : Prop :=
  ∀ t, M.mem t z ↔ M.mem t x ∧ ¬ M.mem t y

def Disjoint (x y : M.obj) : Prop := ∀ a, M.mem a x → ¬ M.mem a y

def NatMul (x y z : M.obj) : Prop :=
  M.mem z M.omega ∧ ∃ p, ProdSet M x y p ∧ M.Equinum p z

def NatAdd (x y z : M.obj) : Prop :=
  M.mem z M.omega ∧ ∃ a b, Disjoint M a b ∧ UnionOf M a b z ∧
    M.Equinum x a ∧ M.Equinum y b

def Ratio (q a b : M.obj) : Prop :=
  M.mem a M.omega ∧ M.mem b M.omega ∧ b ≠ M.empty ∧ q = M.ordered a b

def PosRat (q : M.obj) : Prop := ∃ a b, Ratio M q a b ∧ a ≠ M.empty

def RatLT (q r : M.obj) : Prop :=
  ∃ a b c d l h, Ratio M q a b ∧ Ratio M r c d ∧
    NatMul M a d l ∧ NatMul M c b h ∧ M.mem l h

def RatSum (q r s : M.obj) : Prop :=
  ∃ a b c d l h t v, Ratio M q a b ∧ Ratio M r c d ∧
    NatMul M a d l ∧ NatMul M c b h ∧ NatAdd M l h t ∧
    NatMul M b d v ∧ Ratio M s t v

def UnitOne (o : M.obj) : Prop :=
  ∀ q, M.mem q o ↔ PosRat M q ∧ RatLT M q (M.ordered M.one M.one)

def Cut (x : M.obj) : Prop :=
  (∃ b, PosRat M b ∧ ¬ M.mem b x) ∧
  (∀ q, M.mem q x → PosRat M q ∧ ∃ r, M.mem r x ∧ RatLT M q r) ∧
  ∀ q r, PosRat M q → M.mem r x → RatLT M q r → M.mem q x

def LT (x y : M.obj) : Prop := M.sub x y ∧ x ≠ y

def Add (x y z : M.obj) : Prop :=
  (x = M.empty ∧ y = z) ∨ (y = M.empty ∧ x = z) ∨
  (x ≠ M.empty ∧ y ≠ M.empty ∧ z ≠ M.empty ∧ ∀ r, M.mem r z ↔ PosRat M r ∧ ∃ p q t,
    (M.mem p x ∨ p = M.ordered M.empty M.one) ∧
    (M.mem q y ∨ q = M.ordered M.empty M.one) ∧
    RatSum M p q t ∧ RatLT M r t)

def Interval (i : M.obj) : Prop :=
  ∃ o, UnitOne M o ∧ ∀ x, M.mem x i ↔ Cut M x ∧ x ≠ M.empty ∧ LT M x o

def Ray (i t a : M.obj) : Prop :=
  ∀ x, M.mem x a ↔ M.mem x i ∧ LT M x t

def UnionSeq (f a : M.obj) : Prop :=
  ∀ x, M.mem x a ↔ ∃ n, M.mem n M.omega ∧ M.mem x (M.app f n)

def Sigma (x b : M.obj) : Prop :=
  M.sub b (M.power x) ∧ M.mem x b ∧
  (∀ a t c, M.mem a b → M.mem t b → Diff M a t c → M.mem c b) ∧
  ∀ f a, M.Map f M.omega b → UnionSeq M f a → M.mem a b

def Generated (x b : M.obj) (gen : M.obj → Prop) : Prop :=
  Sigma M x b ∧ (∀ a, gen a → M.mem a b) ∧
    ∀ c, Sigma M x c → (∀ a, gen a → M.mem a c) → M.sub b c

def BorelI (i b : M.obj) : Prop :=
  Interval M i ∧ Generated M i b (fun a => ∃ t, M.mem t i ∧ Ray M i t a)

def Product (i b y c p d : M.obj) : Prop :=
  ProdSet M i y p ∧ Generated M p d (fun a =>
    ∃ s t, M.mem s b ∧ M.mem t c ∧ ProdSet M s t a)

def Pre (x f a s : M.obj) : Prop :=
  ∀ t, M.mem t s ↔ M.mem t x ∧ M.mem (M.app f t) a

def Meas (x b y c f : M.obj) : Prop :=
  M.Map f x y ∧ ∀ a, M.mem a c → ∃ s, M.mem s b ∧ Pre M x f a s

/-- Actual Borel isomorphism onto a nonempty Borel subspace. -/
def Standard (i b y c : M.obj) : Prop :=
  y ≠ M.empty ∧ Sigma M y c ∧ ∃ a f, M.mem a b ∧ M.sub a i ∧ M.Map f y a ∧
    M.InjOn f y ∧ M.Onto f y a ∧
    ∀ s, M.mem s c ↔ ∃ t, M.mem t b ∧ Pre M y f t s

def Inc (f : M.obj) : Prop :=
  ∀ n, M.mem n M.omega → M.sub (M.app f n) (M.app f (M.succ n))

def Probability (x b μ : M.obj) : Prop :=
  Sigma M x b ∧ (∃ r, M.Map μ b r) ∧
  (∀ a, M.mem a b → Cut M (M.app μ a)) ∧
  M.app μ M.empty = M.empty ∧ UnitOne M (M.app μ x) ∧
  (∀ a c t, M.mem a b → M.mem c b → Disjoint M a c → UnionOf M a c t →
    Add M (M.app μ a) (M.app μ c) (M.app μ t)) ∧
  ∀ f a, M.Map f M.omega b → Inc M f → UnionSeq M f a →
    ∀ q, M.mem q (M.app μ a) ↔ ∃ n, M.mem n M.omega ∧ M.mem q (M.app μ (M.app f n))

def Leb (i b l : M.obj) : Prop :=
  BorelI M i b ∧ Probability M i b l ∧ ∀ t a, M.mem t i → Ray M i t a → M.app l a = t

def Atomless (i μ : M.obj) : Prop :=
  ∀ x, M.mem x i → M.app μ (M.singleton x) = M.empty

def Kernel (i b y c Q : M.obj) : Prop :=
  (∃ r, M.Map Q i r) ∧ (∀ x, M.mem x i → Probability M y c (M.app Q x)) ∧
    ∀ a q, M.mem a c → PosRat M q → ∃ s, M.mem s b ∧
      ∀ x, M.mem x s ↔ M.mem x i ∧ M.mem q (M.app (M.app Q x) a)

def SectionAt (y a x s : M.obj) : Prop :=
  ∀ z, M.mem z s ↔ M.mem z y ∧ M.mem (M.ordered x z) a

def VerticalNull (y Q a x : M.obj) : Prop :=
  ∃ s, SectionAt M y a x s ∧ M.app (M.app Q x) s = M.empty

def AE (i b μ : M.obj) (p : M.obj → Prop) : Prop :=
  ∃ s, M.mem s b ∧ M.app μ s = M.empty ∧ ∀ x, M.mem x i → ¬ M.mem x s → p x

def HasAtom (y ν : M.obj) : Prop :=
  ∃ z, M.mem z y ∧ M.app ν (M.singleton z) ≠ M.empty

def Pure (y ν : M.obj) : Prop :=
  ∃ s, M.sub s y ∧ M.AtMost s M.omega ∧ UnitOne M (M.app ν s)

def FirstMarginal (b y μ ρ : M.obj) : Prop :=
  ∀ a, M.mem a b → ∃ t, ProdSet M a y t ∧ M.app ρ t = M.app μ a

/-- The null ideal of μQ is given by its vertical section test. -/
def PQ (i b y p d μ Q ρ : M.obj) : Prop :=
  Probability M p d ρ ∧ FirstMarginal M b y μ ρ ∧
  ∀ a, M.mem a d → AE M i b μ (VerticalNull M y Q a) → M.app ρ a = M.empty

def Hit (i f a : M.obj) : Prop :=
  ∃ x, M.mem x i ∧ M.mem (M.ordered x (M.app f x)) a

/-- The book's graph family in its original joint-law presentation. -/
def Graph (i b y p d μ f ρ : M.obj) : Prop :=
  Probability M p d ρ ∧ FirstMarginal M b y μ ρ ∧
  ∀ a, M.mem a d → ¬ Hit M i f a → M.app ρ a = M.empty

def Realizes (i b y p d μ Q f : M.obj) : Prop :=
  M.Map f i y ∧ ∀ ρ, Graph M i b y p d μ f ρ ↔ PQ M i b y p d μ Q ρ

def Enlarges (i b e : M.obj) : Prop :=
  ∃ f, M.Map f M.omega (M.power i) ∧
    Generated M i e (fun a => M.mem a b ∨ ∃ n, M.mem n M.omega ∧ a = M.app f n)

def AllExtensions (i b l : M.obj) : Prop :=
  ∀ e, Enlarges M i b e → ∃ ρ, Probability M i e ρ ∧
    ∀ a, M.mem a b → M.app ρ a = M.app l a

def Extreme (d : M.obj) (F : M.obj → Prop) (ρ : M.obj) : Prop :=
  F ρ ∧ ∀ α β, F α → F β →
    (∀ a, M.mem a d → ∃ t, Add M (M.app α a) (M.app β a) t ∧
      Add M (M.app ρ a) (M.app ρ a) t) → α = β

def Near (a ρ η ε : M.obj) : Prop :=
  ∃ t u, Add M (M.app η a) ε t ∧ Add M (M.app ρ a) ε u ∧
    LT M (M.app ρ a) t ∧ LT M (M.app η a) u

def DenseExtreme (d : M.obj) (F : M.obj → Prop) : Prop :=
  ∀ ρ, F ρ → ∀ s ε, M.sub s d → (∃ n, M.mem n M.omega ∧ M.Equinum s n) →
    Cut M ε → ε ≠ M.empty → ∃ η, Extreme M d F η ∧
      ∀ a, M.mem a s → Near M a ρ η ε

end IU11121
