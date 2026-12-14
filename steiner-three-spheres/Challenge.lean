module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Card

/-! # Steiner’s three spheres

Statements in ordinary Euclidean 3-space. The only geometric input is four
vertices with nonzero scalar triple product. Neither ball positions nor
assignments of balls to vertices are supplied. The declarations at the
end, not the implementations in the proof modules, are the targets. -/

@[expose] public section

noncomputable section
namespace Steiner

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev I := Fin 4

/-- Center and radius of a Euclidean ball. -/
@[ext] structure Ball where
  center : V
  radius : ℝ

/-- External contact, expressed in center and radius coordinates. -/
def Ball.contacts (b d : Ball) := ‖b.center - d.center‖ = b.radius + d.radius

open scoped Classical

/-- An unordered triple satisfying P, with positive radii and all three contacts. -/
def Trio (P : Ball → Prop) (S : Finset Ball) : Prop :=
  S.card = 3 ∧ (∀ b ∈ S, P b) ∧ ∀ b ∈ S, ∀ d ∈ S, b ≠ d → b.contacts d

namespace Raw
variable (v : I → V)

/-- The solid tetrahedron, as the convex hull of the input vertices. -/
def solid (x : V) := ∃ w : I → ℝ, (∑ i, w i) = 1 ∧ (∑ i, w i • v i) = x ∧ ∀ i, 0 ≤ w i

/-- The closed triangular face opposite vertex i. -/
def face (i : I) (x : V) :=
  ∃ w : I → ℝ, (∑ j, w j) = 1 ∧ (∑ j, w j • v j) = x ∧ (∀ j, 0 ≤ w j) ∧ w i = 0

def inside (b : Ball) : Prop :=
  0 < b.radius ∧ ∀ x : V, ‖x - b.center‖ ≤ b.radius → solid v x

def touches (b : Ball) (i : I) := ∃ x, ‖x - b.center‖ ≤ b.radius ∧ face v i x

def strict (b : Ball) :=
  inside v b ∧ ∃ i, (∀ j, j ≠ i → touches v b j) ∧ ¬ touches v b i

def inclusive (b : Ball) := inside v b ∧ ∃ i, ∀ j, j ≠ i → touches v b j

abbrev Strict := {S : Finset Ball // Trio (strict v) S}
abbrev Inclusive := {S : Finset Ball // Trio (inclusive v) S}

end Raw

/-- A finite construction from the given vertex coordinates using field
arithmetic and real square roots, with the domain checks made explicit. -/
inductive Build (v : I → V) : ℝ → Prop
  | coord (i : I) (j : Fin 3) : Build v (v i j)
  | zero : Build v 0
  | one : Build v 1
  | add {x y} : Build v x → Build v y → Build v (x+y)
  | sub {x y} : Build v x → Build v y → Build v (x-y)
  | mul {x y} : Build v x → Build v y → Build v (x*y)
  | div {x y} : Build v x → Build v y → y ≠ 0 → Build v (x/y)
  | sqrt {x} : Build v x → 0 ≤ x → Build v (Real.sqrt x)

namespace Density

abbrev Three (K : Type*) := Fin 3 → K

variable {K : Type*} [CommRing K]
def mul3 (a b : Three K) := a 0*b 0 + a 1*b 1 + a 2*b 2

def cross (a b : Three K) : Three K :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

def det (a b c : Three K) := mul3 a (cross b c)

end Density

open Density

/-- Scalar triple product of the three edge vectors issuing from vertex 0. -/
def orientedVolume (v : I → V) :=
  det (v 1 - v 0).ofLp (v 2 - v 0).ofLp (v 3 - v 0).ofLp

def vec (a b c : ℝ) : V := WithLp.toLp 2 ![a,b,c]

namespace Disphenoid
def integers : I → V :=
  ![vec 4 3 1, vec 4 (-3) (-1),vec (-4) 3 (-1),vec (-4) (-3) 1]
end Disphenoid

namespace Elim
variable {R : Type*} [CommRing R]

def octic (x : R) :=
  278178577766359020576000000000*x^8
  + 150687801298161634074624000000*x^7
  + 288477292113395676547706880000*x^6
  + 123257859382546820829020160000*x^5
  + 97927466950122764093245440000*x^4
  + 22679176524054222796554240000*x^3
  - 26952292738273513995141120000*x^2
  - 4086496957559549106585600000*x
  + 1754052520663380108902400000
end Elim

end Steiner
end

noncomputable section
namespace Steiner.Spheres
open Raw Elim Polynomial
open Disphenoid (integers)

/-- A test ball is determined by three face contacts and external contact
with the insphere. Both characterizations are biconditionals: they also
assert existence, positivity of the radii and uniqueness. -/
def Tests (v : I → V) (B : I → Ball) : Prop :=
  ∃ c : Ball,
    (∀ b, inside v b ∧ (∀ i, touches v b i) ↔ b = c) ∧
    (∀ i b, inside v b ∧ (∀ j, j ≠ i → touches v b j) ∧ c.contacts b ↔ b = B i)

/-- Count exact external contacts once each. An overlap is not a contact. -/
def h (B : I → Ball) :=
  Nat.card {p : I × I // p.1 < p.2 ∧ (B p.1).contacts (B p.2)}

/-- Positive gap between two closed test balls. -/
def gap (B : I → Ball) (i j : I) :=
  (B i).radius + (B j).radius < ‖(B i).center - (B j).center‖

def disjoint (B : I → Ball) := ∀ ⦃i j : I⦄, i ≠ j → gap B i j

/-- Every triple has at least one radius outside the radical closure
of the rationals, even allowing complex intermediate quantities. -/
def obstruction (v : I → V) :=
  ∀ S : Inclusive v, ∃ b ∈ S.val, (b.radius : ℂ) ∉ solvableByRad ℚ ℂ

/-- A distinct triple is listed in increasing order. For a repeated
corner, list it twice first. Its test ball must overlap the third
corner's test ball strictly, not just touch. -/
abbrev Pattern := I × I × I

def enabled (B : I → Ball) (p : Pattern) :=
  ((p.1 < p.2.1 ∧ p.2.1 < p.2.2) ∧
    gap B p.1 p.2.1 ∧ gap B p.1 p.2.2 ∧ gap B p.2.1 p.2.2) ∨
  ((p.1 = p.2.1 ∧ p.1 ≠ p.2.2) ∧
    ¬ gap B p.1 p.2.2 ∧ ¬ (B p.1).contacts (B p.2.2))

/-- The four test balls exist and are unique for any tetrahedron. -/
theorem test_balls (v : I → V) (hd : orientedVolume v ≠ 0) :
    ∃! B : I → Ball, Tests v B := by
  sorry

/-- No vertex occurs in two touching or overlapping pairs. -/
theorem matching (v : I → V) (hd : orientedVolume v ≠ 0) (B : I → Ball)
    (t : Tests v B) (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ¬ gap B i j → gap B i k := by
  sorry

/-- Every strict triple comes from exactly one enabled corner pattern,
and each such pattern gives exactly one unordered triple. The corner of
each ball is identified by the face it misses. -/
theorem positions (v : I → V) (hd : orientedVolume v ≠ 0) (B : I → Ball)
    (t : Tests v B) :
    ∃ f : {p : Pattern // enabled B p} ≃ Strict v, ∀ p,
      ∃ a b c : Ball,
        ¬ touches v a p.val.1 ∧ ¬ touches v b p.val.2.1 ∧ ¬ touches v c p.val.2.2 ∧
        ∀ d, d ∈ (f p).val ↔ d = a ∨ d = b ∨ d = c := by
  sorry

/-- A touching pair gives exactly one additional solution. These are
precisely the triples containing the insphere, and the other two balls
are the test balls of that pair. -/
theorem insphere_pairs (v : I → V) (hd : orientedVolume v ≠ 0) (B : I → Ball)
    (t : Tests v B) (c : Ball) (hc : inside v c ∧ ∀ i, touches v c i) :
    ∃ f : {p : I × I // p.1 < p.2 ∧ (B p.1).contacts (B p.2)} ≃
      {S : Inclusive v // c ∈ S.val},
      ∀ p d, d ∈ (f p).val.val ↔ d = c ∨ d = B p.val.1 ∨ d = B p.val.2 := by
  sorry

/-- Unordered triples of actual balls. A fourth face contact is forbidden
for Strict and allowed for Inclusive. No corner assignment is prescribed. -/
theorem count (v : I → V) (hd : orientedVolume v ≠ 0) (B : I → Ball)
    (t : Tests v B) :
    Finite (Strict v) ∧ Finite (Inclusive v) ∧ h B ≤ 2 ∧
    Nat.card (Strict v) = 4 - 2 * h B ∧ Nat.card (Inclusive v) = 4 - h B ∧
    Nonempty (Inclusive v) ∧ (Nonempty (Strict v) ↔ h B < 2) := by
  sorry

/-- All three rows of the count table occur. -/
theorem attainment (k : ℕ) (hk : k ≤ 2) :
    ∃ (v : I → V) (B : I → Ball), orientedVolume v ≠ 0 ∧ Tests v B ∧
      h B = k ∧ Nat.card (Strict v) = 4 - 2 * k ∧ Nat.card (Inclusive v) = 4 - k := by
  sorry

/-- One touching or overlapping pair suffices for a construction using
arithmetic and real square roots of nonnegative inputs. -/
theorem construction (v : I → V) (hd : orientedVolume v ≠ 0) (B : I → Ball)
    (t : Tests v B) (i j : I) (ij : i ≠ j) (hn : ¬ gap B i j) :
    ∃ S : Inclusive v, ∀ b ∈ S.val, Build v b.radius ∧ ∀ k, Build v (b.center k) := by
  sorry

/-- At the four sign choices of (4,3,1) with positive product, none of
the solutions can be obtained by radicals. In each solution some radius
gives a root of the displayed octic after normalizing by the inradius 12/13. -/
theorem integer_tetrahedron :
    orientedVolume integers ≠ 0 ∧ (∃ B, Tests integers B ∧ disjoint B) ∧
    Nat.card (Strict integers) = 4 ∧ Nat.card (Inclusive integers) = 4 ∧
    obstruction integers ∧
    ∀ S : Inclusive integers, ∃ b ∈ S.val, octic (1 - b.radius / (12/13)) = 0 := by
  sorry

/-- The unscaled octic is irreducible over ℚ and has Galois group S₈. -/
theorem galois :
    Irreducible (octic (X : ℚ[X])) ∧
      Nonempty ((octic (X : ℚ[X])).Gal ≃* Equiv.Perm (Fin 8)) := by
  sorry

/-- In the disjoint-test regime there are rational counterexamples
arbitrarily close to the given vertices in their original coordinates. -/
theorem density (v : I → V) (hd : orientedVolume v ≠ 0) (B : I → Ball)
    (t : Tests v B) (hs : disjoint B) (ε : ℝ) (hε : 0 < ε) :
    ∃ (w : I → V) (C : I → Ball), orientedVolume w ≠ 0 ∧
      (∀ i, ‖w i - v i‖ < ε) ∧ (∀ i j, ∃ a : ℚ, (a : ℝ) = w i j) ∧
      Tests w C ∧ disjoint C ∧ Nat.card (Strict w) = 4 ∧
      Nat.card (Inclusive w) = 4 ∧ obstruction w := by
  sorry

end Steiner.Spheres
end
