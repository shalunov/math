import CohenModel
set_option autoImplicit false
set_option warningAsError true
open IU16410
namespace Brief824
universe u
variable (M : Sets.{u})
structure ZF : Prop where
  ext : ∀ a b, (∀ x, M.mem x a ↔ M.mem x b) → a = b
  empty_spec : ∀ x, ¬ M.mem x M.empty
  pair_spec : ∀ a b x, M.mem x (M.pair a b) ↔ x = a ∨ x = b
  union_spec : ∀ a x, M.mem x (M.sUnion a) ↔ ∃ b, M.mem b a ∧ M.mem x b
  power_spec : ∀ a x, M.mem x (M.power a) ↔ M.sub x a
  infinity : M.inductiveSet M.omega ∧ ∀ a, M.inductiveSet a → M.sub M.omega a
  foundation : ∀ a, a ≠ M.empty → ∃ b, M.mem b a ∧ ∀ x, M.mem x b → ¬ M.mem x a
  separation : ∀ (p : Formula) (s : Nat → M.obj) a,
    ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ p.holds M.mem (push x s)
  replacement : ∀ (p : Formula) (s : Nat → M.obj) a,
    (∀ x, M.mem x a → ∃ y, p.holds M.mem (push y (push x s)) ∧
      ∀ z, p.holds M.mem (push z (push x s)) → z = y) →
    ∃ b, ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ p.holds M.mem (push y (push x s))
  application : ∀ f x y, M.atPair f x y → (∀ z, M.atPair f x z → z = y) → M.app f x = y

def nat (n : M.obj) := M.mem n M.omega
def real (x : M.obj) := M.Map x M.omega M.two
def MaxAt (i j k : M.obj) :=
  (k = i ∧ (i = j ∨ M.mem j i)) ∨ (k = j ∧ M.mem i j)

-- Index pairs by increasing maximum, breaking ties lexicographically.
def idx (i j k : M.obj) :=
  nat M i ∧ nat M j ∧ nat M k ∧ ∃ S, M.Equinum k S ∧
    ∀ t, M.mem t S ↔ ∃ a b c d, nat M a ∧ nat M b ∧ t = M.ordered a b ∧
      MaxAt M a b c ∧ MaxAt M i j d ∧
      (M.mem c d ∨ (c = d ∧ (M.mem a i ∨ (a = i ∧ M.mem b j))))

def edge (p i j : M.obj) := ∃ k, idx M i j k ∧ M.app p k = M.one
def code (p : M.obj) :=
  real M p ∧ ∀ S, M.sub S M.omega → S ≠ M.empty →
    ∃ i, M.mem i S ∧ ∀ j, M.mem j S → ¬ edge M p i j

-- Nodes (0,k), (1,k) read the kth bit of x, r. All others are NOR gates.
-- Node (2,h) tests output bit h, or h = 0 for one membership test.
def eval (p x r h : M.obj) :=
  ∃ V t, M.sub V M.omega ∧ idx M M.two h t ∧ M.mem t V ∧
    ∀ a k i, idx M a k i → (M.mem i V ↔
      (a = M.empty ∧ M.app x k = M.one) ∨ (a = M.one ∧ M.app r k = M.one) ∨
      (¬ M.mem a M.two ∧ ∀ j, edge M p i j → ¬ M.mem j V))

-- Internal oracle register machine. Op 0 increments, op 1 branches on
-- zero and decrements if nonzero, other ops branch on an oracle bit.
def step (y op reg yes no i s j t : M.obj) :=
  let u := M.app op i
  let a := M.app reg i
  let v := M.app s a
  let w := M.app t a
  let b := M.app yes i
  let c := M.app no i
  (∀ k, nat M k → k ≠ a → M.app t k = M.app s k) ∧
  ((u = M.empty ∧ j = b ∧ w = M.succ v) ∨
   (u = M.one ∧ ((v = M.empty ∧ j = b ∧ w = v) ∨ (v = M.succ w ∧ j = c))) ∨
   (¬ M.mem u M.two ∧ w = v ∧
     ((M.app y v = M.one ∧ j = b) ∨ (M.app y v = M.empty ∧ j = c))))

def tle (x y : M.obj) :=
  ∃ l op reg yes no, nat M l ∧ M.Map op l M.omega ∧ M.Map reg l M.omega ∧
    M.Map yes l M.omega ∧ M.Map no l M.omega ∧
    ∀ n, nat M n → ∃ h pc R B, nat M h ∧ M.Map pc (M.succ h) M.omega ∧
      M.Map R (M.succ h) B ∧ (∀ i, M.mem i (M.succ h) → M.Map (M.app R i) M.omega M.omega) ∧
      M.app pc M.empty = M.empty ∧ M.app (M.app R M.empty) M.empty = n ∧
      (∀ a, nat M a → a ≠ M.empty → M.app (M.app R M.empty) a = M.empty) ∧
      (∀ i, M.mem i h → M.mem (M.app pc i) l ∧
        step M y op reg yes no (M.app pc i) (M.app R i)
          (M.app pc (M.succ i)) (M.app R (M.succ i))) ∧
      ¬ M.mem (M.app pc h) l ∧ M.app (M.app R h) M.empty = M.app x n

def cone (P : M.obj → Prop) :=
  ∃ b, real M b ∧ ∀ x, real M x → tle M b x → P x
def I (p x r : M.obj) := eval M p x r M.empty
def ideal (p x : M.obj) :=
  (∃ r, real M r ∧ I M p x r) ∧
  (∀ r s, real M r → real M s → tle M r s → I M p x s → I M p x r) ∧
  (∀ r s, real M r → real M s → I M p x r → I M p x s →
    ∃ t, real M t ∧ I M p x t ∧ tle M r t ∧ tle M s t)
def codedMap (f : M.obj) :=
  (∃ C, (∀ x, M.mem x C ↔ real M x) ∧ M.Map f C C) ∧
  ∃ p, code M p ∧ ∀ x i, real M x → nat M i →
    (M.app (M.app f x) i = M.one ↔ eval M p x x i)

def Corollary824 : Prop :=
  ∀ A : Sets.{u}, ZF A →
    (∀ p, code A p → (∀ x, real A x → ideal A p x) →
      (∀ r, real A r → cone A (fun x => I A p x r)) →
      cone A (fun x => I A p x x)) ∧
    (∀ f, codedMap A f →
      (∀ r, real A r → cone A (fun x => tle A r (A.app f x))) →
      cone A (fun x => tle A x (A.app f x)))
#check Corollary824
#print Corollary824
#print axioms Corollary824
end Brief824
