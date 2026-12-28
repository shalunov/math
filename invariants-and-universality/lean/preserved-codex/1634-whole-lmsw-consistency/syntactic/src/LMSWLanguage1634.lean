import Codes1634

/-! The ordinary membership interpretations of the four assertions.
All functions, sets of reals, topological tests, sequence lengths and
quantifiers belong to the current structure. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634.Syntax
open IU16410 IU16410.Hull

namespace LMSW
variable (M : Sets.{0})

def Product (z a b : M.obj) : Prop :=
  ∀ t, M.mem t z ↔ ∃ x y, M.mem x a ∧ M.mem y b ∧ t = M.ordered x y

def Square (X Z D : M.obj) : Prop :=
  M.Map D Z X ∧ ∀ H, M.Map H Z X →
    ∃ f g, M.Map f X X ∧ M.Map g X X ∧
      ∀ x y, M.mem x X → M.mem y X →
        M.app H (M.ordered x y) = M.app D (M.ordered (M.app f x) (M.app g y))

def agrees (i x u : M.obj) : Prop := ∀ j, M.mem j i → (M.mem j x ↔ M.mem j u)

/-- A point outside A has a basic product neighbourhood missing A. -/
def ClosedSet (X A : M.obj) : Prop :=
  ∀ x y, M.mem x X → M.mem y X → ¬M.atPair A x y →
    ∃ i, M.mem i M.omega ∧ ∀ u v, M.mem u X → M.mem v X →
      agrees M i x u → agrees M i y v → ¬M.atPair A u v

def Sigma (X Z D : M.obj) : Prop :=
  ∀ n, M.mem n M.omega → ∃ F, M.Map F M.omega (M.power Z) ∧
    (∀ i, M.mem i M.omega → ClosedSet M X (M.app F i)) ∧
    ∀ x y, M.mem x X → M.mem y X →
      (M.mem n (M.app D (M.ordered x y)) ↔ ∃ i, M.mem i M.omega ∧ M.atPair (M.app F i) x y)

/-- Closure under coordinate bit cylinders, relative complement and
internal countable unions. The universe of this algebra is the square. -/
def Algebra (X Z C : M.obj) : Prop :=
  M.sub C (M.power Z) ∧
  (∀ n, M.mem n M.omega →
    (∃ A, M.mem A C ∧ ∀ x y, M.mem x X → M.mem y X → (M.atPair A x y ↔ M.mem n x)) ∧
    (∃ A, M.mem A C ∧ ∀ x y, M.mem x X → M.mem y X → (M.atPair A x y ↔ M.mem n y))) ∧
  (∀ A, M.mem A C → ∃ B, M.mem B C ∧ ∀ t, M.mem t Z → (M.mem t B ↔ ¬M.mem t A)) ∧
  ∀ S, M.Map S M.omega C → ∃ A, M.mem A C ∧ ∀ t, M.mem t Z →
    (M.mem t A ↔ ∃ i, M.mem i M.omega ∧ M.mem t (M.app S i))

def Borel (X Z D : M.obj) : Prop :=
  ∀ n, M.mem n M.omega → ∀ C, Algebra M X Z C →
    ∃ A, M.mem A C ∧ ∀ x y, M.mem x X → M.mem y X →
      (M.atPair A x y ↔ M.mem n (M.app D (M.ordered x y)))

/-- A single binary relation on the larger label set fails on some
binary table with the specified asymmetric domain. -/
def Obstruction (b a : M.obj) : Prop :=
  ∃ W, Product M W b a ∧ ∀ E, ∃ R, M.sub R W ∧
    ¬∃ f g, M.Map f b b ∧ M.Map g a b ∧ ∀ i j, M.mem i b → M.mem j a →
      (M.atPair R i j ↔ M.atPair E (M.app f i) (M.app g j))

def Arithmetic : Prop :=
  ∃ c, M.Next M.omegaTwo c ∧ M.Equinum (M.power M.omega) M.omegaTwo ∧
    M.Equinum (M.power M.omegaOne) c

def positive : Prop :=
  Arithmetic M ∧ ∃ X Z D, X = M.power M.omega ∧ Product M Z X X ∧
    Square M X Z D ∧ Sigma M X Z D

def intermediate : Prop :=
  Arithmetic M ∧ ∃ X Z, X = M.power M.omega ∧ Product M Z X X ∧
    (∃ D, Square M X Z D) ∧ ¬∃ D, Square M X Z D ∧ Borel M X Z D

def negative : Prop :=
  Arithmetic M ∧ Obstruction M M.omegaTwo M.omegaOne ∧
    ¬∃ X Z D, X = M.power M.omega ∧ Product M Z X X ∧ Square M X Z D

def tri (x y z : M.obj) := M.ordered x (M.ordered y z)
def quad (x y z w : M.obj) := M.ordered x (tri M y z w)

def Four (k : M.obj) : Prop :=
  ∃ B T U, Product M B k k ∧ Product M T k B ∧ Product M U k T ∧
    ∃ D, M.Map D U k ∧ ∀ H, M.Map H U k →
      ∃ f g h i, M.Map f T k ∧ M.Map g T k ∧ M.Map h T k ∧ M.Map i T k ∧
        ∀ x y z w, M.mem x k → M.mem y k → M.mem z k → M.mem w k →
          M.app H (quad M x y z w) =
            M.app D (quad M (M.app f (tri M y z w)) (M.app g (tri M x z w))
              (M.app h (tri M x y w)) (M.app i (tri M x y z)))

def fourOutcome : Prop :=
  ∃ k, M.Next M.omegaTwo k ∧ M.Equinum (M.power M.omega) k ∧ Four M k

end LMSW
end IU1634.Syntax
