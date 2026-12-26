import CohenModel

open IU16410
noncomputable section
namespace IU823FO
universe u
open Classical

/-- Skolem notation for ZF. No prescriptions on app, K or successor cardinals.
The two schemes quantify over the public pure membership syntax. -/
structure Model extends Sets.{u} where
  ext : ∀ a b, (∀ x, mem x a ↔ mem x b) → a = b
  empty_spec : ∀ x, ¬ mem x empty
  pair_spec : ∀ a b x, mem x (pair a b) ↔ x = a ∨ x = b
  union_spec : ∀ a x, mem x (sUnion a) ↔ ∃ b, mem b a ∧ mem x b
  power_spec : ∀ a x, mem x (power a) ↔ toSets.sub x a
  infinity : toSets.inductiveSet omega ∧ ∀ a, toSets.inductiveSet a → toSets.sub omega a
  foundation : ∀ a, a ≠ empty → ∃ b, mem b a ∧ ∀ x, mem x b → ¬ mem x a
  separation : ∀ (p : Formula) (s : Nat → obj) a,
    ∃ b, ∀ x, mem x b ↔ mem x a ∧ p.holds mem (push x s)
  replacement : ∀ (p : Formula) (s : Nat → obj) a,
    (∀ x, mem x a → ∃ y, p.holds mem (push y (push x s)) ∧
      ∀ z, p.holds mem (push z (push x s)) → z = y) →
    ∃ b, ∀ y, mem y b ↔ ∃ x, mem x a ∧ p.holds mem (push y (push x s))

variable {M : Model.{u}}
structure N (M : Model.{u}) where
  v : M.obj
  ok : M.mem v M.omega

instance : Zero (N M) := ⟨⟨M.empty,M.infinity.1.1⟩⟩
def S (i : N M) : N M := ⟨M.succ i.v,M.infinity.1.2 _ i.ok⟩
instance : One (N M) := ⟨S 0⟩
instance : LT (N M) := ⟨fun i j => M.mem i.v j.v⟩
instance : LE (N M) := ⟨fun i j => i = j ∨ i < j⟩

/-- A definable choice of the unique value, defaulting when ill-formed. -/
def pick {X : Type u} (b : X) (P : X → Prop) : X :=
  if h : ∃ x, P x ∧ ∀ z, P z → z = x then h.choose else b

def asN (M : Model.{u}) (x : M.obj) : N M :=
  if h : M.mem x M.omega then ⟨x,h⟩ else 0
def read (M : Model.{u}) (f i : M.obj) : M.obj := pick M.empty (M.atPair f i)
def val (M : Model.{u}) (f : M.obj) (i : N M) : N M := asN M (read M f i.v)

def Trace (b : N M) (g : N M → N M → N M) (n : N M) (f : M.obj) :=
  val M f 0 = b ∧ ∀ i : N M, i < n → val M f (S i) = g i (val M f i)
def iter (b : N M) (g : N M → N M → N M) (n : N M) :=
  pick (0 : N M) fun y => ∃ f, Trace b g n f ∧ val M f n = y
def plus (i j : N M) := iter i (fun _ k => S k) j
def pred (i : N M) := iter 0 (fun k _ => k) i
def tri (i : N M) := iter 0 (fun j k => plus k (S j)) i
def cp (i j : N M) := plus (tri (plus i j)) j
def lo (n : N M) := pick (0 : N M) fun a => ∃ b, cp a b = n
def hi (n : N M) := pick (0 : N M) fun b => ∃ a, cp a b = n

/-- Graphs are always sets of the model, even for nonstandard input lengths. -/
def Graph (f : N M → N M) (s : M.obj) :=
  ∀ t, M.mem t s ↔ ∃ i : N M, t = M.ordered i.v (f i).v
def Inside (f : N M → N M) := ∃ s, Graph f s
def Table (W : M.obj) (f : N M → N M) := ∃ s, M.mem s W ∧ Graph f s

/-- A universal instruction set for total computations relative to a binary
oracle. Unbounded least search is admitted exactly when it is total.
Each table is a function on the model's own omega. -/
def Instruction (o : N M → N M) (W : M.obj) (t : N M → N M) :=
  t = o ∨ t = id ∨ (∃ a, t = fun _ => a) ∨
  (∃ f : N M → N M, Table W f ∧
    (t = (fun i => S (f i)) ∨ t = (fun i => lo (f i)) ∨ t = (fun i => hi (f i)) ∨
     (∀ i, f (cp i (t i)) = 0 ∧ ∀ j, j < t i → f (cp i j) ≠ 0))) ∨
  (∃ f g : N M → N M, Table W f ∧ Table W g ∧
    (t = (fun i => f (g i)) ∨ t = (fun i => cp (f i) (g i)) ∨
     t = (fun i => iter (f (lo i)) (fun j k => g (cp (lo i) (cp j k))) (hi i)))) ∨
  (∃ f g h : N M → N M, Table W f ∧ Table W g ∧ Table W h ∧
     t = (fun i => if f i = 0 then g i else h i))
def Closed (o : N M → N M) (W : M.obj) := ∀ t : N M → N M,
  Inside t → Instruction o W t → Table W t
def Computes (o t : N M → N M) := Inside t ∧ ∀ W, Closed o W → Table W t

structure Real (M : Model.{u}) where
  v : M.obj
  sub : M.sub v M.omega

def bit (a : Real M) (i : N M) : N M := if M.mem i.v a.v then 1 else 0
def TLe (a b : Real M) := Computes (bit b) (bit a)
def Degree (a : Real M) (d : M.obj) :=
  ∀ z, M.mem z d ↔ ∃ b : Real M, z = b.v ∧ TLe a b ∧ TLe b a
def degree (a : Real M) := pick M.empty (Degree a)
def Join (a b c : Real M) :=
  ∀ i : N M, bit c (plus i i) = bit a i ∧ bit c (S (plus i i)) = bit b i
def join (a b : Real M) := pick a (Join a b)

def history (p q : N M → N M) (n : N M) :=
  iter 0 (fun i h => cp h (cp (p i) (q i))) n
def pairPlay (p q : N M → N M) (z : M.obj) :=
  ∃ f g, Graph p f ∧ Graph q g ∧ z = M.ordered f g
def Wins (M : Model.{u}) (W : M.obj) (first : Prop) :=
  ∃ s : N M → N M, Inside s ∧ ∀ p q : N M → N M, Inside p → Inside q →
    (∀ n, if first then p n = s (cp n (history p q n))
                 else q n = s (cp (cp n (history p q n)) (p n))) →
      ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ first)

/-- Ordinary Gale–Stewart determinacy, writing one natural move per player
per round. The length is included in each history key, including length zero. -/
def AD (M : Model.{u}) :=
  ∀ W, (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) →
    Wins M W True ∨ Wins M W False

def Field (I : Real M → M.obj) :=
  ∃ s, ∀ z, M.mem z s ↔ ∃ x : Real M, z = M.ordered x.v (I x)

/-- One literal arbitrary-model assertion. -/
def Printed (M : Model.{u}) :=
  AD M → ∀ I : Real M → M.obj, Field I →
    (∀ x d, M.mem d (I x) → ∃ a : Real M, d = degree a) →
    (∀ x, ∃ a : Real M, M.mem (degree a) (I x)) →
    (∀ x a b : Real M, TLe a b → M.mem (degree b) (I x) → M.mem (degree a) (I x)) →
    (∀ x a b : Real M, M.mem (degree a) (I x) → M.mem (degree b) (I x) →
      M.mem (degree (join a b)) (I x)) →
    (∀ r : Real M, ∃ b : Real M, ∀ x, TLe b x → M.mem (degree r) (I x)) →
    ∃ c : Real M, ∀ x, TLe c x → M.mem (degree x) (I x)

end IU823FO
