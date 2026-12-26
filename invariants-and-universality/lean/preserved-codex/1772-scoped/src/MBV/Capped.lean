import MBV.Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open SparseSpectrum
variable {P : Type u} [Preorder P] {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r
local notation "I" => Index r

/-- A ground labelling of the ordinal by cofinal levels. -/
structure Levels (r : Cardinal.{u}) where
  rank : DeltaCount.Stage r → Index r
  small : ∀ i, #{x | rank x ≤ i} < r
  wide : ∀ k < r, ∃ i, k ≤ #{x | rank x ≤ i}

/-- A degree below the singular cardinal. At each vertex a Boolean
cover selects a bound. The neighbors on the selected piece can be
listed by a partial function on the corresponding short initial part.
Unused slots and repeated occurrences are allowed. -/
def Capped (l : Levels r) (G : BooleanSimpleGraph B V) : Prop :=
  ∃ (tag : V → I → B) (port : V → V → V → B),
    (∀ x, (⨆ i, tag x i) = ⊤) ∧
    (∀ x a y z, y ≠ z → Disjoint (port x a y) (port x a z)) ∧
    ∀ x y i, tag x i ⊓ G.bit x y ≤ ⨆ a : {a // l.rank a ≤ i}, port x a.val y

def Ranked (m : Levels r) (G : BooleanSimpleGraph B V) : Prop :=
  ∃ (pos : V → V → B) (tag : V → I → B),
    (∀ x, (⨆ a, pos x a) = ⊤) ∧
    (∀ x a b, a ≠ b → Disjoint (pos x a) (pos x b)) ∧
    (∀ x y a, x ≠ y → Disjoint (pos x a) (pos y a)) ∧
    (∀ x, (⨆ i, tag x i) = ⊤) ∧
    (∀ x i j, i ≠ j → Disjoint (tag x i) (tag x j)) ∧
    ∀ x y a b i, max (m.rank a) i < m.rank b →
      pos x a ⊓ pos y b ⊓ tag x i ⊓ G.bit x y = ⊥

end MixedBV
