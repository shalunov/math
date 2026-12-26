import Mathlib.ModelTheory.Graph
import Mathlib.ModelTheory.Definability

/-!
Chapter 8, Theorem 8.4.1. Membership semantics for arbitrary models.
The only nonlogical symbol of the language is interpreted as membership.
There is no simple-graph theory and no external powerset axiom.
-/
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
namespace IU841

universe u
variable {M : Type u} [Language.graph.Structure M]

structure Data (M : Type u) where
  z : M
  o : M
  b : M
  w : M
  C : M
  Y : M
  q : M
  O : M
  I : M

def E (x y : M) : Prop := RelMap adj ![x, y]
def el (a x : M) := E x a
def sub (a b : M) := ∀ x, E x a → E x b
def spec (a : M) (P : M → Prop) := ∀ x, E x a ↔ P x
def up (x y a : M) := spec a (fun t => t = x ∨ t = y)
def op (x y p : M) := ∃ a b, up x x a ∧ up x y b ∧ up a b p
def ap (r x y : M) := ∃ p, E p r ∧ op x y p
def rel (A B : M → Prop) (r : M) :=
  ∀ p, E p r → ∃ x y, A x ∧ B y ∧ op x y p
def fn (A B : M → Prop) (f : M) :=
  rel A B f ∧ ∀ x, A x → ∃! y, B y ∧ ap f x y
def sc (x y : M) := spec y (fun t => E t x ∨ t = x)
def un (f a : M) := spec a (fun x => ∃ i t, ap f i t ∧ E x t)
def read (p : M) (P : M → Prop) (v : M) := ∃ a, spec a P ∧ ap p a v
def le (x y : M) := ∀ i a r, ap x i a → ap y i r → sub a r
def below (p k : M) := ∀ a x y, ap p a x → ap k a y → le x y

namespace Data
variable (d : Data M)

def indSet (a : M) := E d.z a ∧ ∀ x, E x a → ∃ y, sc x y ∧ E y a
def N := el d.w

structure ZF : Prop where
  ext : ∀ a b : M, (∀ x, E x a ↔ E x b) → a = b
  empty : spec d.z (fun _ => False)
  one : sc d.z d.o
  two : sc d.o d.b
  pairing : ∀ x y : M, ∃ a, up x y a
  union : ∀ a : M, ∃ b, spec b (fun x => ∃ t, E t a ∧ E x t)
  power : ∀ a : M, ∃ b, spec b (fun x => sub x a)
  inductiveNat : d.indSet d.w
  leastNat : ∀ a, d.indSet a → sub d.w a
  foundation : ∀ a : M, (∃ x, E x a) → ∃ x, E x a ∧ ∀ t, E t x → ¬ E t a
  separation : ∀ P : Set M, (Set.univ : Set M).Definable₁ Language.graph P →
    ∀ a : M, ∃ b, spec b (fun x => E x a ∧ x ∈ P)
  replacement : ∀ P : Set (M × M), (Set.univ : Set M).Definable₂ Language.graph P →
    ∀ a : M, (∀ x, E x a → ∃! y, (x,y) ∈ P) →
      ∃ b, spec b (fun y => ∃ x, E x a ∧ (x,y) ∈ P)

def hist (h : M) := ∃ n, d.N n ∧ fn (el n) d.N h
def AD :=
  ∀ A : M, (∀ x, E x A → fn d.N d.N x) →
    ∃ t s : M, sub t d.w ∧
      (∀ i j, d.N i → sc i j → (E j t ↔ ¬ E i t)) ∧
      fn d.hist d.N s ∧
      ∀ x, fn d.N d.N x →
        (∀ n h a, E n t → fn (el n) d.N h → sub h x →
          ap s h a → ap x n a) → (E x A ↔ E d.z t)

/-- Internal addition of natural numbers by a finite recursion. -/
def na (x y r : M) :=
  d.N x ∧ d.N y ∧ d.N r ∧ ∃ k f, sc y k ∧ fn (el k) d.N f ∧
    ap f d.z x ∧ ap f y r ∧
    ∀ i j a c, E i y → sc i j → ap f i a → ap f j c → sc a c
def step (x n : M) (P : M → M → Prop) :=
  ∃ j a c, sc n j ∧ ap x n a ∧ ap x j c ∧ P a c
def dbl (x n : M) := step x n (fun a c => d.na a a c)
/-- The integer at index i is floor(2^i x). The cofinal zero bits
remove the second expansion of a dyadic rational. -/
def num (x : M) :=
  fn d.N d.N x ∧
  (∀ i, d.N i → d.dbl x i ∨
    step x i (fun a c => ∃ k, d.na a a k ∧ sc k c)) ∧
  (∀ n, d.N n → ∃ i, d.N i ∧ sub n i ∧ d.dbl x i)
def eps (n x : M) :=
  d.num x ∧ ap x n d.o ∧ ∀ i, d.N i → sub n i → d.dbl x i
def plus (x y r : M) :=
  d.num x ∧ d.num y ∧ d.num r ∧ ∀ i a g c,
    ap x i a → ap y i g → ap r i c →
      ∃ k, d.na a g k ∧ (k = c ∨ sc k c)
def dist (x y e : M) := d.plus x e y ∨ d.plus y e x
def supV (P : M → Prop) (v : M) :=
  d.num v ∧ (∀ e, P e → le e v) ∧
    ∀ r, d.num r → (∀ e, P e → le e r) → le v r
def law (A : M → Prop) (p : M) :=
  fn A d.num p ∧ ap p d.z d.O ∧
  (∀ a c x y, ap p a x → ap p c y → (¬ ∃ i, E i a ∧ E i c) →
    ∃ e r, spec e (fun i => E i a ∨ E i c) ∧
      ap p e r ∧ d.plus x y r) ∧
  ∀ f, fn d.N A f →
    (∀ i j a c, E i j → ap f i a → ap f j c → sub a c) →
    ∃ e v, un f e ∧ ap p e v ∧
      d.supV (fun x => ∃ i a, ap f i a ∧ ap p a x) v
def prob (X p : M) := d.law (fun a => sub a X) p ∧ ap p X d.I
def word (s : M) := ∃ n, d.N n ∧ fn (el n) (el d.b) s
def cyl (s a : M) := spec a (fun x => E x d.C ∧ sub s x)
def sigma (F : M) :=
  (∀ a, E a F → sub a d.C) ∧
  (∀ s, d.word s → ∃ a, E a F ∧ d.cyl s a) ∧
  (∀ a, E a F → ∃ c, E c F ∧
    spec c (fun x => E x d.C ∧ ¬ E x a)) ∧
  ∀ f, fn d.N (el F) f → ∃ a, E a F ∧ un f a
def bor (a : M) := sub a d.C ∧ ∀ F, d.sigma F → E a F
def compact (a : M) :=
  sub a d.C ∧ ∀ x, E x d.C → ¬ E x a →
    ∃ s, d.word s ∧ sub s x ∧ ∀ y, E y a → ¬ sub s y
def fair (L : M) :=
  d.prob d.C L ∧ ∀ n s, d.N n → fn (el n) (el d.b) s →
    ∃ a v, d.cyl s a ∧ ap L a v ∧ d.eps n v
def represented (p : M) :=
  d.law (fun a => sub a d.Y) p ∧ ∃ r, d.law d.bor r ∧ ∀ a v, ap p a v →
    ∃ l h, ap r l v ∧ ap r h v ∧
      (∀ x, E x l → ∃ y, ap d.q x y ∧ E y a) ∧
      (∀ x y, ap d.q x y → E y a → E x h)
def cap (K r : M) :=
  d.law d.bor r ∧ ∀ a, d.compact a →
    ∃ x y, ap r a x ∧
      read K (fun t => ∃ i, E i a ∧ ap d.q i t) y ∧ le x y
def tv (K p e : M) :=
  d.supV (fun t => ∃ a x y, ap K a x ∧ ap p a y ∧ d.dist x y t) e
def lower (X p f n r : M) :=
  d.num r ∧ ∃ m k s v, ap d.I n m ∧ sc m k ∧ fn (el k) d.num s ∧
    ap s d.z d.O ∧ ap s m v ∧
    (∀ i, E i m → ∃ j a c t, sc i j ∧ ap s i a ∧ ap s j c ∧
      read p (fun x => E x X ∧
        ∃ y h, ap f x y ∧ ap y n h ∧ E i h) t ∧
      d.plus a t c) ∧
    ∀ i j a, d.na n i j → ap v i a → ap r j a
def integral (X p : M) (F : M → M → Prop) (v : M) :=
  ∃ f, fn (el X) d.num f ∧
    (∀ x y, E x X → (ap f x y ↔ F x y)) ∧
    d.supV (fun r => ∃ n, d.N n ∧ d.lower X p f n r) v
def gap (L K H e : M) :=
  ∃ a c, d.integral d.C L (fun x => read K (ap H x)) a ∧
    d.integral d.Y K (fun y => read L (fun x => ap H x y)) c ∧
    d.dist a c e
def rect (a x y : M) := ∃ s t, ap a s t ∧ sub s x ∧ sub t y
def test (L T : M) :=
  fn d.N (rel d.word d.word) T ∧ ∀ n a y,
    ap T n a → n ≠ d.z → E y d.C →
      ∃ c v, read L (fun x => E x d.C ∧ rect a x y) c ∧ d.eps n v ∧ le c v
def hit (T x y : M) :=
  ∃ t, ap d.q t y ∧ ∀ n a, ap T n a → n ≠ d.z → rect a x t
def score (L K T : M) :=
  d.integral d.C L (fun x => read K (d.hit T x))
def ac (K η : M) := ∀ a, ap K a d.O → ap η a d.O
def same (K T x D : M) :=
  read K (fun y => E y d.Y ∧ ¬ (d.hit T x y ↔ E y D)) d.O
def restrictOff (K R D : M) :=
  ∀ a v, ap R a v → read K (fun y => E y a ∧ ¬ E y D) v
def result (L T D Z K : M) :=
  ∃ R m e, d.represented R ∧ below R K ∧
    (∀ p, d.represented p → below p K → below p R) ∧
    restrictOff K R D ∧
    ap R d.Y m ∧ d.plus m e d.I ∧
    (∃ r, d.cap K r ∧ ap r d.C m) ∧
    (∀ r, d.cap K r → ∃ v, ap r d.C v ∧ le v m) ∧
    (∃ p, d.prob d.Y p ∧ d.represented p ∧ d.tv K p e) ∧
    (∀ p, d.prob d.Y p → d.represented p →
      ∃ v, d.tv K p v ∧ le e v) ∧
    (∃ H, rel (el d.C) (el d.Y) H ∧ d.gap L K H e) ∧
    (∀ H, rel (el d.C) (el d.Y) H →
      ∃ v, d.gap L K H v ∧ le v e) ∧
    d.score L K T e ∧
    (∀ V, d.test L V → ∃ v, d.score L K V v ∧ le v e) ∧
    ∀ x, E x d.C → ¬ E x Z → d.same K T x D

structure Inputs (κ : M) : Prop where
  zf : d.ZF
  ad : d.AD
  cantor : spec d.C (fn d.N (el d.b))
  zero : d.num d.O
  zeroDigits : ∀ n, d.N n → ap d.O n d.z
  unitCode : d.eps d.z d.I
  quotientMap : fn (el d.C) (el d.Y) d.q
  fibers : ∀ y, E y d.Y → (∃ x, ap d.q x y) ∧
    ∃ f, fn (fun x => ap d.q x y) d.N f ∧
      ∀ x t n, ap f x n → ap f t n → x = t
  prior : d.prob d.Y κ

def conclusion (κ : M) :=
  ∃ L T D Z, d.fair L ∧ d.test L T ∧ sub D d.Y ∧ d.bor Z ∧ ap L Z d.O ∧
    d.result L T D Z κ ∧
    ∀ η, d.prob d.Y η → d.ac κ η → d.result L T D Z η
end Data

/-- The target proposition. This declaration records the question only. -/
def Statement {X : Type u} [Nonempty X] [Language.graph.Structure X]
    (z o b w C Y q κ O I : X) : Prop :=
  let d : Data X := ⟨z, o, b, w, C, Y, q, O, I⟩
  d.Inputs κ → d.conclusion κ
end IU841
