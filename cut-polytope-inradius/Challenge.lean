module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace Challenge
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev E (n : ℕ) := EuclideanSpace ℝ (Edge n)
variable {n : ℕ}
def cut (s : Fin n → Bool) : E n :=
  WithLp.toLp 2 (fun e : Edge n => if s e.val.1 = s e.val.2 then (0 : ℝ) else 1)
def poly (n : ℕ) : Set (E n) := convexHull ℝ (Set.range (@cut n))
def half (n : ℕ) : E n := WithLp.toLp 2 (fun _ : Edge n => (1 : ℝ)/2)
def rad : ℝ := 1 / (2 * Real.sqrt 3)
def entry (a : E n) (i j : Fin n) : ℝ :=
  if h : i < j then a ⟨(i,j),h⟩ else if k : j < i then a ⟨(j,i),k⟩ else 0
def Triangle (a : E n) : Prop :=
  ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  ∃ t u v : ℝ, 0 < t ∧ (u = 1 ∨ u = -1) ∧ (v = 1 ∨ v = -1) ∧
    ∀ x : E n, ⟪a,x⟫ = t * (u * entry x i j + v * entry x i k + u*v * entry x j k)
def Supports (a : E n) (c : ℝ) : Prop :=
  a ≠ 0 ∧ (∀ x ∈ poly n, ⟪a,x⟫ ≤ c) ∧ ∃ x ∈ poly n, ⟪a,x⟫ = c
def face (a : E n) (c : ℝ) : Set (E n) := {x ∈ poly n | ⟪a,x⟫ = c}
def Facet (a : E n) (c : ℝ) : Prop :=
  Supports a c ∧ Submodule.span ℝ {z : E n | ∃ x ∈ face a c, ∃ y ∈ face a c, z = x - y}
    = (ℝ ∙ a)ᗮ
def offset (a : E n) (c : ℝ) : ℝ := (c - ⟪a,half n⟫) / ‖a‖

def signed_weight_cut : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ a : E n, ∃ s : Fin n → Bool,
    (∀ t, (∑ e, a e * cut t e) ≤ ∑ e, a e * cut s e) ∧
    (∑ e, a e) / 2 + rad * Real.sqrt (∑ e, (a e)^2) ≤ ∑ e, a e * cut s e ∧
    ((∑ e, a e * cut s e) = (∑ e, a e) / 2 + rad * Real.sqrt (∑ e, (a e)^2) ↔
      a = 0 ∨ Triangle a)

def inradius : Prop :=
  ∀ {n : ℕ}, 3 ≤ n →
    Metric.closedBall (half n) rad ⊆ poly n ∧
    IsGreatest {r : ℝ | ∃ z : E n, Metric.closedBall z r ⊆ poly n} rad ∧
    ∀ (z : E n) (r : ℝ), rad ≤ r → Metric.closedBall z r ⊆ poly n →
      r = rad ∧ z = half n

def support_distance : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ (a : E n) (c : ℝ), Supports a c →
    rad ≤ offset a c ∧ (offset a c = rad ↔ Triangle a) ∧
    (offset a c = rad → Facet a c)

def touching_facets : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ (a : E n) (c : ℝ),
    (Facet a c ∧ offset a c = rad) ↔
    (Triangle a ∧ c = ⟪a,half n⟫ + rad * ‖a‖)

def triangle_inequalities : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ i j k : Fin n, i < j → j < k →
    ∀ u v : ℝ, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) →
    ∃ a : E n, (∀ x : E n, ⟪a,x⟫ = u * entry x i j + v * entry x i k + u*v * entry x j k) ∧
      Facet a ((1 + u + v + u*v) / 2) ∧ offset a ((1 + u + v + u*v) / 2) = rad

def metric_facets : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ (a : E n) (c : ℝ), Supports a c →
    Metric.infDist (half n) {x : E n | ⟪a,x⟫ = c} = offset a c ∧
    rad ≤ Metric.infDist (half n) (face a c) ∧
    (Metric.infDist (half n) (face a c) = rad ↔ Triangle a)

end Challenge
