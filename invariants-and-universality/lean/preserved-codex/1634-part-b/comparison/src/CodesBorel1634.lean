import BorelDefs1634

/-! A Borel test in the Boolean-valued universe. The nodes are numbered
by ω, with root 0. Every node takes a countable union of input cylinders
and of positive or complemented child tests. This includes an empty
union, a single cylinder, a single complemented child and an arbitrary
countable union of children. All four incidence matrices are arbitrary
Boolean names. Neither the code, its rank, nor its underlying edge
relation is required to be a fixed ground tree. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal IU1631
universe u

structure Code (B : Type u) where
  left : ℕ → ℕ → B
  right : ℕ → ℕ → B
  pos : ℕ → ℕ → B
  neg : ℕ → ℕ → B

variable {B : Type u} [CompleteBooleanAlgebra B]

def Code.edge (c : Code B) (i j : ℕ) := c.pos i j ⊔ c.neg i j

def Code.step (c : Code B) (x y v : RealName B) (i : ℕ) :=
  ((⨆ n, c.left i n ⊓ x n) ⊔ (⨆ n, c.right i n ⊓ y n)) ⊔
    (⨆ j, (c.pos i j ⊓ v j) ⊔ (c.neg i j ⊓ (v j)ᶜ))

/-- Well-founded induction over all subsets of the nodes, including new ones. -/
def Code.wf (c : Code B) : B :=
  ⨅ s : ℕ → B, (⨅ i, (⨅ j, c.edge i j ⇨ s j) ⇨ s i) ⇨ ⨅ i, s i

abbrev Values (B : Type u) := RealName B → RealName B → ℕ → B

/-- The simultaneous Boolean truth of the node equations. Each input has
a valuation for every node, and its root must give the proposed test. -/
def Code.reads (c : Code B) (v : Values B) (T : Test B) : B :=
  c.wf ⊓ (⨅ x, ⨅ y, same (v x y 0) (T x y) ⊓
    (⨅ i, same (v x y i) (c.step x y (v x y) i)))

def bitTest (T : Test B) : B := ⨆ c : Code B, ⨆ v : Values B, c.reads v T

def borelTruth (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : B :=
  ⨆ F : Decoder B, (⨅ n, bitTest (fun x y => F x y n)) ⊓ universal κ F

def binaryCovers (κ : Cardinal.{u}) (T : Test B) : B :=
  ⨅ a : Color κ → Color κ → B, ⨆ f : Color κ → RealName B, ⨆ g : Color κ → RealName B,
    ⨅ i, ⨅ j, same (T (f i) (g j)) (a i j)

def binaryBorelTruth (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : B :=
  ⨆ T : Test B, bitTest T ⊓ binaryCovers κ T

theorem local_same {p a b : B} (h : p ≤ same a b) : p ⊓ a = p ⊓ b :=
  le_antisymm (le_inf inf_le_left (le_himp_iff.mp (h.trans inf_le_left)))
    (le_inf inf_le_left (le_himp_iff.mp (h.trans inf_le_right)))

end IU1634.Borel
