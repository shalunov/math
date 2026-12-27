import InternalMaps16410

/-!
§13.B.1 in the membership semantics of `CohenModel`. All products, sets of
events, relations, maps and sequences quantified below are objects of M.
The field presentation is finite data from M. Completeness and the
Archimedean condition refer to M's subsets and M's own natural numbers.
-/

namespace IU13B.ModelBT
open IU16410 IU16410.ZFCModel
universe u

variable {M : ZFCModel.{u}}

/-- The union of a family indexed by the model's natural numbers. -/
def UnionOf (M : ZFCModel.{u}) (e U : M.obj) : Prop :=
  ∀ x, M.mem x U ↔ ∃ i, M.mem i M.omega ∧ M.mem x (M.app e i)

structure SigmaOn (M : ZFCModel.{u}) (X b : M.obj) : Prop where
  sets : ∀ E, M.mem E b → M.sub E X
  full : M.mem X b
  compl : ∀ E, M.mem E b → ∃ F, M.mem F b ∧ ∀ x, M.mem x F ↔ M.mem x X ∧ ¬M.mem x E
  union : ∀ e, M.Map e M.omega b → ∃ U, M.mem U b ∧ UnionOf M e U

/-- The Borel sets form the least internal sigma-algebra containing the opens. -/
structure Generated (M : ZFCModel.{u}) (X t b : M.obj) : Prop where
  sigma : SigmaOn M X b
  opens : M.sub t b
  least : ∀ s, SigmaOn M X s → M.sub t s → M.sub b s

def Pre (M : ZFCModel.{u}) (X g V U : M.obj) : Prop :=
  ∀ x, M.mem x U ↔ M.mem x X ∧ M.mem (M.app g x) V

def Continuous (M : ZFCModel.{u}) (X t g : M.obj) : Prop :=
  M.Map g X X ∧ ∀ V, M.mem V t → ∃ U, M.mem U t ∧ Pre M X g V U

def Measurable (M : ZFCModel.{u}) (X b g : M.obj) : Prop :=
  M.Map g X X ∧ ∀ V, M.mem V b → ∃ U, M.mem U b ∧ Pre M X g V U

/-- Product topology specified by open rectangles at each point. -/
def OpenSquare (M : ZFCModel.{u}) (P t U : M.obj) : Prop :=
  M.sub U P ∧ ∀ x y, M.atPair U x y →
    ∃ V W, M.mem V t ∧ M.mem W t ∧ M.mem x V ∧ M.mem y W ∧
      ∀ a b, M.mem a V → M.mem b W → M.atPair U a b

def BorelSquare (M : ZFCModel.{u}) (P t A : M.obj) : Prop :=
  M.sub A P ∧ ∀ s, SigmaOn M P s → (∀ U, OpenSquare M P t U → M.mem U s) → M.mem A s

def SectionAt (M : ZFCModel.{u}) (X A x E : M.obj) : Prop :=
  ∀ y, M.mem y E ↔ M.mem y X ∧ M.atPair A x y

def Sections (M : ZFCModel.{u}) (X b A : M.obj) : Prop :=
  ∀ x, M.mem x X → ∃ E, M.mem E b ∧ SectionAt M X A x E

def Tests (M : ZFCModel.{u}) (X t b A : M.obj) : Prop :=
  ∀ g, Continuous M X t g → ∃ U, M.mem U b ∧
    ∀ x, M.mem x U ↔ M.mem x X ∧ M.atPair A x (M.app g x)

/-- No definability restriction on A. -/
def BT (M : ZFCModel.{u}) (X t b : M.obj) : Prop :=
  ∀ P, M.Product X X P → ∀ A, M.sub A P → Sections M X b A →
    Tests M X t b A → BorelSquare M P t A

def CantorOpen (M : ZFCModel.{u}) (U : M.obj) : Prop :=
  M.sub U (M.power M.omega) ∧ ∀ x, M.mem x U →
    ∃ n, M.mem n M.omega ∧ ∀ y, M.mem y (M.power M.omega) →
      (∀ k, M.mem k n → (M.mem k x ↔ M.mem k y)) → M.mem y U

def CantorBT (M : ZFCModel.{u}) : Prop :=
  ∃ t b, (∀ U, M.mem U t ↔ CantorOpen M U) ∧ Generated M (M.power M.omega) t b ∧
    BT M (M.power M.omega) t b

/-- An internal ordered-field presentation. -/
structure Line (M : ZFCModel.{u}) where
  X : M.obj
  z : M.obj
  o : M.obj
  plus : M.obj
  times : M.obj
  order : M.obj

namespace Line
variable (L : Line M)
def add (a b : M.obj) := M.productAt L.plus a b
def mul (a b : M.obj) := M.productAt L.times a b
def lt (a b : M.obj) := M.atPair L.order a b
def le (a b : M.obj) := a = b ∨ L.lt a b

structure Valid : Prop where
  zero : M.mem L.z L.X
  one : M.mem L.o L.X
  pos : L.lt L.z L.o
  tables : ∃ P, M.Product L.X L.X P ∧ M.Map L.plus P L.X ∧ M.Map L.times P L.X ∧
    M.sub L.order P
  add_comm : ∀ x y, M.mem x L.X → M.mem y L.X → L.add x y = L.add y x
  mul_comm : ∀ x y, M.mem x L.X → M.mem y L.X → L.mul x y = L.mul y x
  add_zero : ∀ x, M.mem x L.X → L.add x L.z = x
  mul_one : ∀ x, M.mem x L.X → L.mul x L.o = x
  neg : ∀ x, M.mem x L.X → ∃ y, M.mem y L.X ∧ L.add x y = L.z
  inv : ∀ x, M.mem x L.X → x ≠ L.z → ∃ y, M.mem y L.X ∧ L.mul x y = L.o
  add_assoc : ∀ x y z, M.mem x L.X → M.mem y L.X → M.mem z L.X →
    L.add (L.add x y) z = L.add x (L.add y z)
  mul_assoc : ∀ x y z, M.mem x L.X → M.mem y L.X → M.mem z L.X →
    L.mul (L.mul x y) z = L.mul x (L.mul y z)
  distrib : ∀ x y z, M.mem x L.X → M.mem y L.X → M.mem z L.X →
    L.mul x (L.add y z) = L.add (L.mul x y) (L.mul x z)
  irrefl : ∀ x, M.mem x L.X → ¬L.lt x x
  total : ∀ x y, M.mem x L.X → M.mem y L.X → x = y ∨ L.lt x y ∨ L.lt y x
  trans : ∀ x y z, M.mem x L.X → M.mem y L.X → M.mem z L.X → L.lt x y → L.lt y z → L.lt x z
  shift : ∀ x y z, M.mem x L.X → M.mem y L.X → M.mem z L.X →
    L.lt x y → L.lt (L.add x z) (L.add y z)
  positive : ∀ x y, M.mem x L.X → M.mem y L.X → L.lt L.z x → L.lt L.z y → L.lt L.z (L.mul x y)
  complete : ∀ A, M.sub A L.X → (∃ x, M.mem x A) →
    (∃ u, M.mem u L.X ∧ ∀ x, M.mem x A → L.le x u) →
    ∃ r, M.mem r L.X ∧ (∀ x, M.mem x A → L.le x r) ∧
      ∀ u, M.mem u L.X → (∀ x, M.mem x A → L.le x u) → L.le r u
  archimedean : ∃ N, M.Map N M.omega L.X ∧ M.app N M.empty = L.z ∧
    (∀ i, M.mem i M.omega → M.app N (M.succ i) = L.add (M.app N i) L.o) ∧
    ∀ x, M.mem x L.X → ∃ i, M.mem i M.omega ∧ L.lt x (M.app N i)

/-- On the line, open bounded intervals form a basis. -/
def Open (U : M.obj) : Prop :=
  M.sub U L.X ∧ ∀ x, M.mem x U →
    ∃ a b, M.mem a L.X ∧ M.mem b L.X ∧ L.lt a x ∧ L.lt x b ∧
      ∀ y, M.mem y L.X → L.lt a y → L.lt y b → M.mem y U

def RealBT (t b : M.obj) := BT M L.X t b



def Disjoint (e : M.obj) : Prop :=
  ∀ i j, M.mem i M.omega → M.mem j M.omega →
    ∀ y, M.mem y (M.app e i) → M.mem y (M.app e j) → i = j

/-- The sequence p is the actual sequence of finite partial sums starting
at the empty sum. Its supremum is taken inside the ordered field. -/
def Sum (k x e v : M.obj) : Prop :=
  ∃ p, M.Map p M.omega L.X ∧ M.app p M.empty = L.z ∧
    (∀ i, M.mem i M.omega →
      M.app p (M.succ i) = L.add (M.app p i) (M.productAt k x (M.app e i))) ∧
    (∀ i, M.mem i M.omega → L.le (M.app p i) v) ∧
    ∀ u, M.mem u L.X → (∀ i, M.mem i M.omega → L.le (M.app p i) u) → L.le v u

structure Kernel (b k : M.obj) : Prop where
  table : ∃ D, M.Product L.X b D ∧ M.Map k D L.X
  mass : ∀ x, M.mem x L.X → M.productAt k x L.X = L.o
  empty : ∀ x, M.mem x L.X → M.productAt k x M.empty = L.z
  range : ∀ x E, M.mem x L.X → M.mem E b →
    L.le L.z (M.productAt k x E) ∧ L.le (M.productAt k x E) L.o
  additive : ∀ x e U, M.mem x L.X → M.Map e M.omega b → Disjoint (M := M) e →
    M.mem U b → UnionOf M e U → L.Sum k x e (M.productAt k x U)
  measurable : ∀ E V, M.mem E b → M.mem V b → ∃ T, M.mem T b ∧
    ∀ x, M.mem x T ↔ M.mem x L.X ∧ M.mem (M.productAt k x E) V

def KernelBT (t b : M.obj) : Prop :=
  ∀ P, M.Product L.X L.X P → ∀ A, M.sub A P → Sections M L.X b A →
    (∀ k, L.Kernel b k → ∀ V, M.mem V b → ∃ T, M.mem T b ∧
      ∀ x, M.mem x T ↔ M.mem x L.X ∧
        ∃ E, M.mem E b ∧ SectionAt M L.X A x E ∧ M.mem (M.productAt k x E) V) →
    BorelSquare M P t A

def TotalBT (b : M.obj) : Prop :=
  ∀ f, M.Map f L.X L.X →
    (∀ g, Measurable M L.X b g → ∃ T, M.mem T b ∧
      ∀ x, M.mem x T ↔ M.mem x L.X ∧ M.app f x = M.app g x) → Measurable M L.X b f
end Line

/-- Same-model conclusion of §13.B.1. -/
def Conclusion (M : ZFCModel.{u}) : Prop :=
  CantorBT M ∧ ∃ L : Line M, L.Valid ∧ ∃ t b, (∀ U, M.mem U t ↔ L.Open U) ∧
    Generated M L.X t b ∧ L.RealBT t b ∧ L.KernelBT t b ∧ L.TotalBT b

end IU13B.ModelBT
