import IU1077MarkerCrossing
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G]

/-- The auxiliary projections come from a primitive infinite cyclic
subgroup. A period of the line is the proposed new relator. -/
structure Marking (W : Alphabet G) (δ m : ℕ) (t : G) where
  M : ℕ
  P : Spin G 0
  f : ℤ → G
  pos : δ + 1 ≤ M
  coherent : P.Coherent
  flat : P.Flat
  rigid : P.AxisRigid
  shadows : P.FiniteShadows
  seq : P.Sequence W M m f t
  bound : ∀ a x y, P.d a x y ≤ W.d x y + M
  pass : ∀ a b x y, 100*M < P.d a a b → W.d a b ≤ P.d a a b + 4*M →
    P.d a a x ≤ 2*M → P.d a b y ≤ M →
    W.d x a + W.d a b + W.d b y ≤ W.d x y + 20*M

end
end IU1077.Spin
