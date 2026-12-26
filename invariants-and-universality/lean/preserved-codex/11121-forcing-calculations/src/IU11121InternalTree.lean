import IU11121Iteration

/-! The two local tree forcings as relations on an IU16410 membership
structure. Finite arities, masks, weights and levels are all model objects.
The arithmetic growth comparison uses an integer form of the logarithmic
inequality. No functions on the external natural numbers are the model's
trees or weights. -/
open IU16410
namespace IU11121.InternalTree
open Measured
variable (M : Sets.{0})

def numeral : ℕ → M.obj
  | 0 => M.empty
  | n+1 => M.succ (numeral n)

def powerNat (a b c : M.obj) :=
  M.mem a M.omega ∧ M.mem b M.omega ∧ M.mem c M.omega ∧
  ∃ z, (∀ f, M.mem f z ↔ M.Map f b a) ∧ M.Equinum z c

/-- Write C = 2^(2k+7), W = 2^C and L = 2^(2^(k+3)) + 1.
For δ = next - L * old the growth inequality is
W * W^δ < (W+1)^δ, i.e. δ * log₂(1+1/W) > C. -/
def Growth (k old v : M.obj) :=
  ∃ a b c w r s t u δ left right prod,
    NatAdd M k k a ∧ NatAdd M a (numeral M 7) b ∧ powerNat M M.two b c ∧
    powerNat M M.two c w ∧ NatAdd M k (numeral M 3) r ∧ powerNat M M.two r s ∧
    powerNat M M.two s t ∧ NatMul M (M.succ t) old u ∧ NatAdd M u δ v ∧
    powerNat M w δ left ∧ powerNat M (M.succ w) δ right ∧ NatMul M w left prod ∧
    M.mem prod right

def Scale (Φ N : M.obj) :=
  (∃ r, M.Map Φ M.omega r) ∧ M.Map N M.omega M.omega ∧
  ∀ k, M.mem k M.omega →
    M.Map (M.app Φ k) M.omega M.omega ∧
    (∃ u, NatAdd M k (numeral M 4) u ∧ powerNat M M.two u (M.app (M.app Φ k) M.empty)) ∧
    (∀ i, M.mem i M.omega → Growth M k (M.app (M.app Φ k) i)
      (M.app (M.app Φ k) (M.succ i))) ∧
    ∃ e n, powerNat M M.two e n ∧ M.sub n (M.app (M.app Φ k) (M.succ k)) ∧
      M.mem (M.app (M.app Φ k) (M.succ k)) (M.app N k) ∧
      powerNat M M.two (M.succ e) (M.app N k)

def arity (d : Kind) (N k : M.obj) : M.obj :=
  match d with
  | .star => M.app N k
  | .random => M.one

def Node (d : Kind) (N s k : M.obj) :=
  M.mem k M.omega ∧ (∃ r, M.Map s k r) ∧
  ∀ i, M.mem i k → M.Map (M.app s i) (arity M d N i) M.two

def Mask (m g : M.obj) := ∃ u, M.sub u m ∧ M.Map g u M.two

def Creature (d : Kind) (Φ N k n g P : M.obj) :=
  M.mem n M.omega ∧ M.sub n k ∧ Mask M (arity M d N k) g ∧ P ≠ M.empty ∧
  (∀ w, M.mem w P → M.Map w (arity M d N k) M.two ∧ M.sub g w) ∧
  (d = .random → n = k ∧ g = M.empty) ∧
  (d = .star → ∃ i, M.mem i M.omega ∧ NatAdd M n i k ∧
    M.AtMost g (M.app (M.app Φ k) i))

def Cell (p s k n g P : M.obj) :=
  M.app p s = M.ordered k (M.ordered n (M.ordered g P))

def Child (d : Kind) (N T s k v : M.obj) :=
  M.mem v T ∧ Node M d N v (M.succ k) ∧ M.sub s v

def Tree (d : Kind) (Φ N p T root : M.obj) :=
  (∃ r, M.Map p T r) ∧ M.mem root T ∧
  ∀ s, M.mem s T → M.sub root s ∧
    (∀ v i, Node M d N v i → M.sub root v → M.sub v s → M.mem v T) ∧
    ∃ k n g P, Cell M p s k n g P ∧ Node M d N s k ∧ Creature M d Φ N k n g P ∧
      ∀ w, M.mem w P ↔ ∃ v, Child M d N T s k v ∧ M.app v k = w

def Norms (T p : M.obj) :=
  ∀ m, M.mem m M.omega → ∃ N, M.mem N M.omega ∧
    ∀ s k n g P, M.mem s T → Cell M p s k n g P → M.sub N k → M.sub m n

def Check (d : Kind) (N k g h : M.obj) :=
  Mask M (arity M d N k) h ∧ M.sub g h ∧
    (d = .random → h = M.empty) ∧
    (d = .star → ∃ a b z, NatAdd M k (numeral M 3) a ∧ powerNat M M.two a b ∧
      Diff M h g z ∧ M.AtMost z b)

/-- The cardinal of D is the denominator and that of S the sum of
integer weights over all allowed children satisfying this mask.
Weights are in common units 1/base at the entire finite cut. -/
def LocalBound (d : Kind) (N T W s k g : M.obj) :=
  ∀ h, Check M d N k g h →
    ∃ D S,
      (∀ w, M.mem w D ↔ M.Map w (arity M d N k) M.two ∧ M.sub h w) ∧
      (∀ z, M.mem z S ↔ ∃ v i, Child M d N T s k v ∧ M.sub h (M.app v k) ∧
        M.mem i (M.app W v) ∧ z = M.ordered v i) ∧
      ∃ prod, ProdSet M D (M.app W s) prod ∧ M.AtMost prod S

/-- A single lower bound 1/m for every finite truncation. -/
def Positive (d : Kind) (N p T root : M.obj) :=
  ∃ m, M.mem m M.omega ∧ m ≠ M.empty ∧
    ∀ L, M.mem L M.omega → ∃ W base total,
      M.Map W T M.omega ∧ M.mem base M.omega ∧ base ≠ M.empty ∧
      NatMul M m (M.app W root) total ∧ M.sub base total ∧
      (∀ s, M.mem s T → M.sub (M.app W s) base) ∧
      ∀ s k n g P, M.mem s T → Cell M p s k n g P → M.mem k L →
        LocalBound M d N T W s k g

def Condition (d : Kind) (Φ N p : M.obj) :=
  ∃ T r, Tree M d Φ N p T r ∧ Norms M T p ∧ Positive M d N p T r

def Refines (p q : M.obj) :=
  ∀ s, (∃ v, M.atPair p s v) → (∃ v, M.atPair q s v) ∧
    ∀ k n g P, Cell M p s k n g P → ∃ l h R, Cell M q s k l h R ∧
      M.sub n l ∧ M.sub h g ∧ M.sub P R

theorem refl (p : M.obj) : Refines M p p := by
  intro s m
  exact ⟨m,fun _ n g P h => ⟨n,g,P,h,fun _ t => t,fun _ t => t,fun _ t => t⟩⟩

theorem trans {p q r : M.obj} (a : Refines M p q) (b : Refines M q r) :
    Refines M p r := by
  intro s m
  obtain ⟨u,e⟩ := a s m
  obtain ⟨v,f⟩ := b s u
  refine ⟨v,?_⟩
  intro k n g P c
  obtain ⟨l,h,R,d,x,y,z⟩ := e k n g P c
  obtain ⟨t,j,S,i,X,Y,Z⟩ := f k l h R d
  exact ⟨t,j,S,i,fun w hw => X w (x w hw),fun w hw => y w (Y w hw),
    fun w hw => Z w (z w hw)⟩

def order (d : Kind) (Φ N : M.obj) : Forcing.Order M where
  valid := Condition M d Φ N
  below := Refines M
  refl := fun p _ => refl M p
  trans := fun {_ _ _} _ _ _ => trans M

/-- Typed interpretation requirement for two stage names on the actual
generic quotient. It has no existence or discharge theorem here. -/
def StageMeaning (st : Forcing.Stage M) (d : Kind) :=
  ∀ G (h : Forcing.Generic st.forcing G),
    ∃ (V : ZFCModel.{0}) (e : h.Domain ≃ V.obj) (Φ N : V.obj),
      (∀ u v, h.mem u v ↔ V.mem (e u) (e v)) ∧ Scale V.toSets Φ N ∧
      (∀ a, h.mem a (h.name st.carrier) ↔ Condition V.toSets d Φ N (e a)) ∧
      (∀ a b, Forcing.HasEdge h.mem (h.name st.relation) a b ↔
        Condition V.toSets d Φ N (e a) ∧ Condition V.toSets d Φ N (e b) ∧ Refines V.toSets (e a) (e b))

def System (Z : M.obj) (st : M.obj → Forcing.Stage M) :=
  Forcing.Split M Z ∧ ∀ i, M.mem i M.omegaTwo →
      StageMeaning M (st i) (Forcing.kind M Z i) ∧
      (∀ p, (st i).forcing.valid p ↔ Forcing.Condition st i p) ∧
      (∀ p q, (st i).forcing.valid p → (st i).forcing.valid q →
        ((st i).forcing.below p q ↔ Forcing.Extension st i p q))

end IU11121.InternalTree
