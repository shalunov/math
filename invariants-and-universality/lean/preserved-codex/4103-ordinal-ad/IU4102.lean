import Init
set_option autoImplicit false
namespace IU4102
universe u

inductive F where
  | mem (i j : Nat)
  | eq (i j : Nat)
  | bot
  | imp (p q : F)
  | all (p : F)

variable {V : Type u} [Membership V V]
def push (x : V) (s : Nat → V) : Nat → V
  | 0 => x
  | n+1 => s n

def sat : F → (Nat → V) → Prop
  | .mem i j, s => s i ∈ s j
  | .eq i j, s => s i = s j
  | .bot, _ => False
  | .imp p q, s => sat p s → sat q s
  | .all p, s => ∀ x : V, sat p (push x s)

def el (a x : V) := x ∈ a
def sub (a b : V) := ∀ x : V, x ∈ a → x ∈ b
def void (a : V) := ∀ x : V, x ∉ a
def two (a x y : V) := ∀ z : V, z ∈ a ↔ z = x ∨ z = y
def succ (x y : V) := ∀ z : V, z ∈ y ↔ z ∈ x ∨ z = x
def induct (a : V) := (∃ z : V, z ∈ a ∧ void z) ∧
  ∀ x : V, x ∈ a → ∃ y : V, y ∈ a ∧ succ x y
def omega (w : V) := induct w ∧ ∀ a : V, induct a → sub w a

def ZF (V : Type u) [Membership V V] : Prop :=
  (∀ a b : V, (∀ x : V, x ∈ a ↔ x ∈ b) → a = b) ∧
  (∀ a : V, ¬ void a → ∃ x : V, x ∈ a ∧ ∀ y : V, y ∈ x → y ∉ a) ∧
  (∃ a : V, induct a) ∧
  (∀ x y : V, ∃ a : V, two a x y) ∧
  (∀ a : V, ∃ b : V, ∀ x : V, x ∈ b ↔ ∃ y : V, y ∈ a ∧ x ∈ y) ∧
  (∀ a : V, ∃ b : V, ∀ x : V, x ∈ b ↔ sub x a) ∧
  (∀ (p : F) (s : Nat → V) (a : V), ∃ b : V, ∀ x : V,
    x ∈ b ↔ x ∈ a ∧ sat p (push x s)) ∧
  (∀ (p : F) (s : Nat → V) (a : V),
    (∀ x : V, x ∈ a → ∃ y : V, ∀ z : V, sat p (push z (push x s)) ↔ z = y) →
    ∃ b : V, ∀ y : V, y ∈ b ↔ ∃ x : V, x ∈ a ∧ sat p (push y (push x s)))

def pair (p x y : V) := ∃ a b : V, two a x x ∧ two b x y ∧ two p a b
def val (f x y : V) := ∃ p : V, p ∈ f ∧ pair p x y
def graph (f : V) (A B : V → Prop) :=
  (∀ p : V, p ∈ f → ∃ x y : V, A x ∧ B y ∧ pair p x y) ∧
  ∀ x : V, A x → ∃ y : V, ∀ z : V, val f x z ↔ z = y
def emb (A B : V → Prop) := ∃ f : V, graph f A B ∧
  ∀ x y z : V, val f x z → val f y z → x = y
def turns (w t : V) := sub t w ∧ ∀ k : V, k ∈ w →
  (void k → k ∈ t) ∧ ∀ l : V, succ k l → (l ∈ t ↔ k ∉ t)
def obey (w t s r : V) (b : Prop) := ∀ k : V, k ∈ w → (k ∈ t ↔ b) →
  ∀ h : V, graph h (el k) (el w) → sub h r → ∀ y : V, val s h y → val r k y
def AD (w : V) := ∀ A : V, (∀ r : V, r ∈ A → graph r (el w) (el w)) →
  ∃ t s : V, turns w t ∧ graph s (fun h => ∃ k : V, k ∈ w ∧ graph h (el k) (el w)) (el w) ∧
  ((∀ r : V, graph r (el w) (el w) → obey w t s r True → r ∈ A) ∨
   (∀ r : V, graph r (el w) (el w) → obey w t s r False → r ∉ A))

def le (x y : V) := x ∈ y ∨ x = y
def tr (a : V) := ∀ x : V, x ∈ a → sub x a
def ord (a : V) := tr a ∧ ∀ x : V, x ∈ a → tr x
def lim (a : V) := ¬ void a ∧ ¬ ∃ x : V, succ x a
def cls (A : V → Prop) (R : V → V → Prop) (c : V) :=
  ∃ x : V, A x ∧ ∀ y : V, y ∈ c ↔ A y ∧ R x y
def fam (f : V) (A : V → Prop) := graph f A (fun _ => True)
def row (f i x : V) := ∃ r : V, val f i r ∧ x ∈ r
def rel (f i x y : V) := ∃ r : V, val f i r ∧ val r x y
def ladder (w a L : V) := fam L (fun i => le i a ∧ lim i) ∧
  ∀ i l : V, val L i l →
    (graph l (el i) (el i) ∧ ∀ k : V, k ∈ i → val l k k) ∨
    (graph l (el w) (el i) ∧
     (∀ j k x y : V, val l j x → val l k y → j ∈ k → x ∈ y) ∧
     ∀ x : V, x ∈ i → ∃ k y : V, val l k y ∧ x ∈ y)
def code (w L C i x : V) :=
  (void i ∧ graph x (el w) (fun b => void b ∨ ∃ z : V, void z ∧ succ z b)) ∨
  (∃ j : V, succ j i ∧ graph x (el w) (row C j)) ∨
  (lim i ∧ fam x (fun k => ∃ j : V, rel L i k j) ∧
    ∀ k j y : V, rel L i k j → val x k y → row C j y)
def hit (E j x y : V) := ∀ k u : V, val x k u →
  ∃ l v : V, val y l v ∧ rel E j u v
def same (L E i x y : V) :=
  (void i ∧ x = y) ∨
  (∃ j : V, succ j i ∧ hit E j x y ∧ hit E j y x) ∨
  (lim i ∧ ∀ k j u v : V, rel L i k j → val x k u → val y k v → rel E j u v)
def tower (w a L C E Q : V) :=
  fam C (fun i => le i a) ∧ fam E (fun i => le i a) ∧ fam Q (fun i => le i a) ∧
  ∀ i : V, le i a →
    (∀ x : V, row C i x ↔ code w L C i x) ∧
    (∀ p : V, row E i p ↔ ∃ x y : V, row C i x ∧ row C i y ∧ pair p x y ∧ same L E i x y) ∧
    (∀ c : V, row Q i c ↔ (void i ∧ void c) ∨ (¬ void i ∧ cls (row C i) (rel E i) c))

def rule (p S T Z : V) := ∃ b : V, pair b T Z ∧ pair p S b
def rules (R θ : V) := ∀ p : V, p ∈ R →
  ∃ S T Z : V, rule p S T Z ∧ sub S θ ∧ sub T θ ∧ ¬ void Z
def eachRule (R : V) (P : V → V → V → Prop) :=
  ∀ p S T Z : V, p ∈ R → rule p S T Z → P S T Z
def meet (K S x y : V) := ∀ i : V, i ∈ S → rel K i x y
def legal (Q a θ R K : V) :=
  fam K (el θ) ∧
  (∀ i : V, i ∈ θ →
    (∀ p : V, row K i p → ∃ x y : V, row Q a x ∧ row Q a y ∧ pair p x y) ∧
    (∀ x : V, row Q a x → rel K i x x) ∧
    (∀ x y : V, rel K i x y → rel K i y x) ∧
    (∀ x y z : V, rel K i x y → rel K i y z → rel K i x z)) ∧
  eachRule R (fun S T Z => ∀ A : V, cls (row Q a) (meet K S) A →
    emb (cls (el A) (meet K T)) (el Z))
def sup (j S s : V) :=
  ∀ x : V, x ∈ s ↔ ∃ i v : V, i ∈ S ∧ val j i v ∧ x ∈ v
def tail (u v d : V) := ord d ∧ ∃ f : V,
  graph f (el d) (fun x => x ∈ v ∧ x ∉ u) ∧
  (∀ x : V, x ∈ v → x ∉ u → ∃ i : V, val f i x) ∧
  ∀ i j x y : V, val f i x → val f j y → (i ∈ j ↔ x ∈ y)
def adm (Q a θ R j : V) := graph j (el θ) (fun x => le x a) ∧
  eachRule R (fun S T Z => ∃ u v d : V, sup j S u ∧ sup j T v ∧
    tail u v d ∧ emb (row Q d) (el Z))
def cost (Q a θ R U d : V) :=
  ∃ j u : V, adm Q a θ R j ∧ sup j U u ∧ tail u a d
def carries (Q a K U : V) (B : V → Prop) :=
  ∃ A : V, cls (row Q a) (meet K U) A ∧ emb B (el A)
def bounds (Q a θ R U : V) := ∃ d : V,
  cost Q a θ R U d ∧ (∀ e : V, cost Q a θ R U e → le d e) ∧
  (∀ K : V, legal Q a θ R K → carries Q a K U (row Q d)) ∧
  (∃ K : V, legal Q a θ R K ∧ ∀ A : V, cls (row Q a) (meet K U) A → emb (el A) (row Q d)) ∧
  (∀ Y : V, (∀ K : V, legal Q a θ R K → carries Q a K U (el Y)) ↔ emb (el Y) (row Q d))

def statement (V : Type u) [Membership V V] : Prop :=
  ZF V → ∀ w : V, omega w → AD w →
  ∀ a : V, ord a → ¬ void a → emb (el a) (el w) →
    (∃ L : V, ladder w a L) ∧
    ∀ L : V, ladder w a L →
      (∃ C E Q : V, tower w a L C E Q) ∧
      ∀ C E Q : V, tower w a L C E Q →
      ∀ θ R U : V, ord θ → rules R θ → sub U θ → bounds Q a θ R U

#check (∀ (V : Type u) [Membership V V], statement V)
end IU4102
