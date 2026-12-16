module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

/-!
# The inradius of the cut polytope
Independent Comparator statements for the six results in the research note.
The proof bodies are in Solution. This file is compiled separately.
-/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace DLP

/-- The unordered edges of the complete simple graph, each represented by its increasing pair. -/
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Real Euclidean space with one coordinate per edge and its usual sum-of-squares norm. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Edge n)
variable {n : ℕ}

/-- The incidence vector of the separated pairs of a Boolean assignment. Constant assignments are allowed. -/
def cut (s : Fin n → Bool) : E n :=
  WithLp.toLp 2 (fun e : Edge n => if s e.val.1 = s e.val.2 then (0 : ℝ) else 1)

/-- The real convex hull of all cut vectors. -/
def poly (n : ℕ) : Set (E n) := convexHull ℝ (Set.range (@cut n))

/-- The vector with every edge coordinate equal to one half. -/
def half (n : ℕ) : E n := WithLp.toLp 2 (fun _ : Edge n => (1 : ℝ)/2)

/-- The proposed Euclidean inradius. -/
def rad : ℝ := 1 / (2 * Real.sqrt 3)

/-- Symmetric access to an edge coordinate, extended by zero on the diagonal. -/
def entry (a : E n) (i j : Fin n) : ℝ :=
  if h : i < j then a ⟨(i,j),h⟩ else if k : j < i then a ⟨(j,i),k⟩ else 0

/-- A positive multiple of one of the four signed triangle normals. The formula specifies the entire functional, so every other edge has coefficient zero. -/
def Triangle (a : E n) : Prop :=
  ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  ∃ t u v : ℝ, 0 < t ∧ (u = 1 ∨ u = -1) ∧ (v = 1 ∨ v = -1) ∧
    ∀ x : E n, ⟪a,x⟫ = t * (u * entry x i j + v * entry x i k + u*v * entry x j k)

/-- The closed half-space with outward normal a contains the hull, and its boundary meets the hull. -/
def Supports (a : E n) (c : ℝ) : Prop :=
  a ≠ 0 ∧ (∀ x ∈ poly n, ⟪a,x⟫ ≤ c) ∧ ∃ x ∈ poly n, ⟪a,x⟫ = c

/-- The part of the hull on the given hyperplane. -/
def face (a : E n) (c : ℝ) : Set (E n) := {x ∈ poly n | ⟪a,x⟫ = c}

/-- A support whose face differences span the full subspace orthogonal to the normal. -/
def Facet (a : E n) (c : ℝ) : Prop :=
  Supports a c ∧ Submodule.span ℝ {z : E n | ∃ x ∈ face a c, ∃ y ∈ face a c, z = x - y}
    = (ℝ ∙ a)ᗮ

/-- Oriented Euclidean distance from the all-halves vector to a supporting plane. -/
def offset (a : E n) (c : ℝ) : ℝ := (c - ⟪a,half n⟫) / ‖a‖

/-- A maximizing cut meets the sharp bound for all real weights. Equality characterizes zero and the signed triangles. -/
theorem signed_weight_cut :
  ∀ {n : ℕ}, 3 ≤ n → ∀ a : E n, ∃ s : Fin n → Bool,
    (∀ t, (∑ e, a e * cut t e) ≤ ∑ e, a e * cut s e) ∧
    (∑ e, a e) / 2 + rad * Real.sqrt (∑ e, (a e)^2) ≤ ∑ e, a e * cut s e ∧
    ((∑ e, a e * cut s e) = (∑ e, a e) / 2 + rad * Real.sqrt (∑ e, (a e)^2) ↔
      a = 0 ∨ Triangle a) := by
  sorry

/-- The all-halves ball fits, its radius is greatest among all centers, and its center is unique. -/
theorem inradius :
  ∀ {n : ℕ}, 3 ≤ n →
    Metric.closedBall (half n) rad ⊆ poly n ∧
    IsGreatest {r : ℝ | ∃ z : E n, Metric.closedBall z r ⊆ poly n} rad ∧
    ∀ (z : E n) (r : ℝ), rad ≤ r → Metric.closedBall z r ⊆ poly n →
      r = rad ∧ z = half n := by
  sorry

/-- Every support at minimum distance has a triangle normal and defines a facet. -/
theorem support_distance :
  ∀ {n : ℕ}, 3 ≤ n → ∀ (a : E n) (c : ℝ), Supports a c →
    rad ≤ offset a c ∧ (offset a c = rad ↔ Triangle a) ∧
    (offset a c = rad → Facet a c) := by
  sorry

/-- The touching facet inequalities are exactly the triangle inequalities, up to positive scale. -/
theorem touching_facets :
  ∀ {n : ℕ}, 3 ≤ n → ∀ (a : E n) (c : ℝ),
    (Facet a c ∧ offset a c = rad) ↔
    (Triangle a ∧ c = ⟪a,half n⟫ + rad * ‖a‖) := by
  sorry

/-- Each of the four choices on each triple gives a facet at the stated distance. Its level is 2 or 0. -/
theorem triangle_inequalities :
  ∀ {n : ℕ}, 3 ≤ n → ∀ i j k : Fin n, i < j → j < k →
    ∀ u v : ℝ, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) →
    ∃ a : E n, (∀ x : E n, ⟪a,x⟫ = u * entry x i j + v * entry x i k + u*v * entry x j k) ∧
      Facet a ((1 + u + v + u*v) / 2) ∧ offset a ((1 + u + v + u*v) / 2) = rad := by
  sorry

/-- The distance formula holds for the supporting plane. For the exposed face itself the minimum distance is attained exactly in the triangle directions. -/
theorem metric_facets :
  ∀ {n : ℕ}, 3 ≤ n → ∀ (a : E n) (c : ℝ), Supports a c →
    Metric.infDist (half n) {x : E n | ⟪a,x⟫ = c} = offset a c ∧
    rad ≤ Metric.infDist (half n) (face a c) ∧
    (Metric.infDist (half n) (face a c) = rad ↔ Triangle a) := by
  sorry

end DLP
