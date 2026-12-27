import IU13B1Sizes

/-! Set-sized elementary embeddings. For each internal finite arity, a
formula is interpreted simultaneously in both structures. The generated
relations start with membership and equality and close under negation,
intersection and existential variation of a coordinate. Quantifying over
internal closed families gives the least such algebra, including all the
model's own finite formulas, without a truth predicate for the universe. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {k U d A B I R : M.obj}

def column (M : ZFCModel.{u}) (n X s t i : M.obj) :=
  M.Map s n X ∧ M.Map t n X ∧
    ∀ h, M.mem h n → h ≠ i → M.app s h = M.app t h

def codes (M : ZFCModel.{u}) (n X U : M.obj) :=
  ∀ s, M.mem s U ↔ M.Map s n X

def atom (M : ZFCModel.{u}) (U D i j : M.obj) (eq : Prop) :=
  ∀ s, M.mem s D ↔ M.mem s U ∧
    ((eq ∧ M.app s i = M.app s j) ∨ (¬eq ∧ M.mem (M.app s i) (M.app s j)))

def minus (M : ZFCModel.{u}) (U D Y : M.obj) :=
  ∀ s, M.mem s Y ↔ M.mem s U ∧ ¬ M.mem s D

def meet (M : ZFCModel.{u}) (D E Y : M.obj) :=
  ∀ s, M.mem s Y ↔ M.mem s D ∧ M.mem s E

def project (M : ZFCModel.{u}) (n X D i Y : M.obj) :=
  ∀ s, M.mem s Y ↔ ∃ t, M.mem t D ∧ column M n X s t i

structure Closed (M : ZFCModel.{u}) (n X Y U V H : M.obj) : Prop where
  atoms : ∀ i j, M.mem i n → M.mem j n → ∀ D E,
    ((atom M U D i j True ∧ atom M V E i j True) ∨
     (atom M U D i j False ∧ atom M V E i j False)) → M.atPair H D E
  neg : ∀ D E, M.atPair H D E → ∀ P Q, minus M U D P → minus M V E Q → M.atPair H P Q
  conj : ∀ D E P Q, M.atPair H D E → M.atPair H P Q →
    ∀ L R, meet M D P L → meet M E Q R → M.atPair H L R
  some : ∀ i, M.mem i n → ∀ D E, M.atPair H D E → ∀ P Q,
    project M n X D i P → project M n Y E i Q → M.atPair H P Q

def Elementary (M : ZFCModel.{u}) (X Y j : M.obj) :=
  M.Map j X Y ∧ M.InjOn j X ∧ ∀ n, M.mem n M.omega → ∀ U V,
    codes M n X U → codes M n Y V → ∀ D E,
    (∀ H, Closed M n X Y U V H → M.atPair H D E) →
    ∀ s t, M.mem s U → M.mem t V →
      (∀ i, M.mem i n → M.app t i = M.app j (M.app s i)) → (M.mem s D ↔ M.mem t E)

/-- V_α is the union of the powersets of all strictly earlier levels. -/
def levels (M : ZFCModel.{u}) (ξ H : M.obj) :=
  (∃ B, M.Map H (M.succ ξ) B) ∧
    ∀ a, M.mem a (M.succ ξ) → ∀ x,
      M.mem x (M.app H a) ↔ ∃ b, M.mem b a ∧ M.sub x (M.app H b)

end IU13B1.Large
