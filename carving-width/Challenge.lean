module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Width-three graph contractions and their arithmetic circuit exponents

Consider a fixed finite undirected graph without loops. Each edge gets an
independent label in Fin n. At each vertex place a separate indeterminate for
each tuple of incident labels. Multiply the selected entries over vertices
and sum over all edge labelings. How many arithmetic gates does this polynomial
need? The model requires an identity of formal polynomials even over finite
fields. Neither monotonicity nor a tensor-contraction schedule is imposed.

All four theorems are unconditional. The last uses two instances of the
rectangular matrix exponent formula in the Solution.
The Lean definitions of that model are adapted from OpenAI/math, result 107.
-/

noncomputable section
namespace Carve.Model.Rectangle

/-- Matrix entry positions in an i by j array. -/
abbrev Pos (i j : ℕ) := Fin i × Fin j

/-- Variables of the left i by k and right k by j factors. -/
abbrev Var (i j k : ℕ) := Pos i k ⊕ Pos k j

/-- Axis length rounded up to the next integer. -/
def side (n : ℕ) (a : ℝ) : ℕ := ⌈(n : ℝ) ^ a⌉₊
end Carve.Model.Rectangle
end
noncomputable section
namespace Carve.Model.Integral

/-- Row and column positions for matrix multiplication. -/
abbrev Pos := Rectangle.Pos

/-- Input positions of the two factors. -/
abbrev Var := Rectangle.Var

/-- The polynomial ring on all entries of both factors. -/
abbrev Poly (F : Type*) [CommRing F] (i j k : ℕ) := MvPolynomial (Var i j k) F

/-- Axis length used in the definition of the exponent. -/
abbrev side := Rectangle.side

/-- The indeterminate at one input position. -/
abbrev input (F : Type*) [CommRing F] {i j k : ℕ} (x : Var i j k) : Poly F i j k :=
  MvPolynomial.X x

/-- Starting from S, make m binary operations with fanout, storing all results in T. -/
inductive Build {K : Type*} [CommRing K] (S : Set K) : ℕ → Set K → Prop
  | nil : Build S 0 S
  | add {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x + y) T)
  | sub {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x - y) T)
  | mul {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x * y) T)

/-- All field constants and all input indeterminates are free. -/
def initial (F : Type*) [CommRing F] (i j k : ℕ) : Set (Poly F i j k) :=
  Set.range (algebraMap F (Poly F i j k)) ∪ Set.range (input F)

/-- The usual polynomial for one entry of the product. -/
def output (F : Type*) [CommRing F] {i j k : ℕ} (p : Pos i j) : Poly F i j k :=
  ∑ l : Fin k, input F (.inl (p.1, l)) * input F (.inr (l, p.2))

/-- One circuit simultaneously produces all output entries. -/
def Computes (F : Type*) [CommRing F] (i j k m : ℕ) : Prop :=
  ∃ T, Build (initial F i j k) m T ∧ ∀ p : Pos i j, output F p ∈ T

/-- The three axis exponents are a,b,c, where c is the summation axis. -/
def Admissible (F : Type*) [CommRing F] (a b c s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ m : ℕ, Computes F (side n a) (side n b) (side n c) m ∧
      (m : ℝ) ≤ C * (n : ℝ) ^ (s + ε)

/-- Infimum of admissible arithmetic exponents for the indicated rectangular shape. -/
def exponent (F : Type*) [CommRing F] (a b c : ℝ) : ℝ := sInf {s | Admissible F a b c s}

end Carve.Model.Integral
end

noncomputable section
namespace Carve
open Finset Model.Integral

/-- Finite graphs use separate types for vertices and edges. Orientation is bookkeeping. -/
structure Graph (V E : Type) where
  src : E → V
  dst : E → V
  sep : ∀ e, src e ≠ dst e

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- An n-valued label for each edge of the indicated set. -/
abbrev Word (n : ℕ) (s : Finset E) := ↥s → Fin n

section
variable {n : ℕ}

/-- Restriction of a global labeling to a set of edges. -/
def read (s : Finset E) (x : E → Fin n) : Word n s := fun i => x i
end

namespace Graph
variable (G : Graph V E)

/-- No two distinct edges have the same pair of endpoints. -/
def Simple : Prop := ∀ i j, (G.src i = G.src j ∧ G.dst i = G.dst j) ∨
    (G.src i = G.dst j ∧ G.dst i = G.src j) → i = j

/-- The edge cut of s; for a singleton, the incident edge set. -/
def rim (s : Finset V) : Finset E :=
  univ.filter fun i => (G.src i ∈ s ∧ G.dst i ∉ s) ∨ (G.src i ∉ s ∧ G.dst i ∈ s)

/-- A rooted binary carving of a vertex set, all node cuts of size at most L. -/
inductive Carved (L : ℕ) : Finset V → Prop where
  | empty : Carved L ∅
  | leaf (v : V) (h : (G.rim {v}).card ≤ L) : Carved L {v}
  | join {s t : Finset V} (hd : Disjoint s t) (hs : Carved L s) (ht : Carved L t)
      (h : (G.rim (s ∪ t)).card ≤ L) : Carved L (s ∪ t)

/-- Every vertex has degree at most three. -/
def Subcubic : Prop := ∀ v, (G.rim {v}).card ≤ 3

/-- There is an edge from one set to the other. -/
def Touch (x y : Finset V) : Prop :=
  ∃ e, (G.src e ∈ x ∧ G.dst e ∈ y) ∨ (G.src e ∈ y ∧ G.dst e ∈ x)

/-- Connected nonempty vertex sets, built by joining adjacent disjoint connected sets. -/
inductive Bond : Finset V → Prop where
  | leaf (v : V) : Bond {v}
  | join {s t : Finset V} (hd : Disjoint s t) (hs : Bond s) (ht : Bond t)
      (htouch : G.Touch s t) : Bond (s ∪ t)

/-- A noncactus witness in a simple graph: three neighbors connected off one vertex. -/
def Three (G : Graph V E) : Prop :=
  ∃ (v : V) (s : Finset V), v ∉ s ∧ G.Bond s ∧ 2 < (G.rim {v} ∩ G.rim s).card

/-- Separate tensor positions for every vertex and incident labeling. -/
abbrev Inputs (n : ℕ) := Σ v : V, Word n (G.rim {v})

variable {R : Type*} [CommRing R] {n : ℕ} (X : G.Inputs n → R)

/-- Product of the selected entries, one per vertex of s. -/
def raw (s : Finset V) (q : E → Fin n) : R :=
  ∏ v ∈ s, X ⟨v, read (G.rim {v}) q⟩

variable (F : Type*) [Field F]

/-- Free constants and input variables for the graph circuit. -/
def start (n : ℕ) : Set (MvPolynomial (G.Inputs n) F) :=
  Set.range (algebraMap F _) ∪ Set.range MvPolynomial.X

variable [Fintype V]

/-- Contraction polynomial of the entire graph, summing over every labeling. -/
def contraction (F : Type*) [Field F] (n : ℕ) : MvPolynomial (G.Inputs n) F :=
  ∑ q : E → Fin n, G.raw MvPolynomial.X univ q

/-- Division-free circuit size O(n^(r+ε)) for each ε > 0; constants may depend on G, F and ε. -/
def Admits (F : Type*) [Field F] (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ m T, Build (G.start F n) m T ∧ G.contraction F n ∈ T ∧
      (m : ℝ) ≤ C * (n : ℝ) ^ (r + ε)

/-- Infimum of nonnegative admissible circuit exponents. -/
def tau (F : Type*) [Field F] : ℝ := sInf {r : ℝ | 0 ≤ r ∧ G.Admits F r}

end Graph

namespace Diamond
/-- K₄ minus one edge, here missing edge 23. -/
def graph : Graph (Fin 4) (Fin 5) :=
  ⟨![0,0,1,0,1], ![1,2,2,3,3], by decide⟩

end Diamond

namespace K4
/-- The complete graph on four vertices. -/
def graph : Graph (Fin 4) (Fin 6) :=
  ⟨![0,0,1,0,1,2], ![1,2,2,3,3,3], by decide⟩

end K4
end Carve
end

noncomputable section
namespace Carve.Graph
open Finset Carve.Model.Integral

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] (G : Graph V E)

/-- Four pairwise adjacent, pairwise disjoint connected sets: a usual K₄ minor. -/
def Four : Prop :=
  ∃ f : Fin 4 → Finset V, (∀ i, G.Bond (f i)) ∧
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧
    (∀ i j, i ≠ j → G.Touch (f i) (f j))

variable [Fintype V] (F : Type*) [Field F]

/-- Width three is equivalent to maximum degree at most three and no tetrahedron minor. -/
theorem forbidden :
    G.Carved 3 univ ↔ G.Subcubic ∧ ¬ G.Four := by
  sorry

/-- Sharp comparison, unconditionally. The simple diamond attains the largest
exponent at width at most three. At larger widths, a graph is at least as
hard as the tetrahedron unless it already requires exponent at least four. -/
theorem extremizers :
    Diamond.graph.Simple ∧ Diamond.graph.Carved 3 univ ∧
    K4.graph.Simple ∧ K4.graph.Subcubic ∧ ¬K4.graph.Carved 3 univ ∧
    (G.Carved 3 univ → G.tau F ≤ Diamond.graph.tau F) ∧
    (G.Subcubic → ¬ G.Carved 3 univ → K4.graph.tau F ≤ G.tau F) ∧
    (¬ G.Subcubic → 4 ≤ G.tau F) := by
  sorry

/-- Matrix-exponent version, with no assumption on either rectangular exponent.
At width at most three, a simple noncactus attains the maximum. Cacti are cubic
or easier. Every graph outside width three satisfies the stated lower bound. -/
theorem rectangular :
    Diamond.graph.tau F = max 3 (exponent F 2 1 1) ∧
    (G.Carved 3 univ → G.tau F ≤ max 3 (exponent F 2 1 1)) ∧
    (¬G.Carved 3 univ → min 4 (exponent F 3 3 3 / 2) ≤ G.tau F) ∧
    (G.Simple → G.Carved 3 univ →
      (G.Three → G.tau F = max 3 (exponent F 2 1 1)) ∧ (¬G.Three → G.tau F ≤ 3)) := by
  sorry

/-- Numerical specialization using the rectangular multiplication formula. -/
theorem numerical :
    (G.tau F ≤ 25/8 ↔ G.Carved 3 univ) ∧
    (G.tau F < 27/8 ↔ G.Carved 3 univ) ∧
    Diamond.graph.tau F = 25/8 ∧
    (G.Simple → (G.tau F = 25/8 ↔ G.Carved 3 univ ∧ G.Three)) := by
  sorry

end Carve.Graph
end
