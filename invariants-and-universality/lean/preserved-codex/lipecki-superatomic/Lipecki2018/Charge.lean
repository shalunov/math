import Lipecki2018.Stone
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-! Positive quasi-measures and the two descriptions of principal band control. -/
open Set MeasureTheory
namespace Lipecki2018
variable {Ω : Type*} {M N R : Set (Set Ω)} {A B : Set Ω} {μ ν τ : Set Ω → ℝ}

/-- A finite positive additive set function. Values outside the algebra play no role. -/
structure Charge (R : Set (Set Ω)) (ν : Set Ω → ℝ) : Prop where
  nonneg : ∀ ⦃A⦄, A ∈ R → 0 ≤ ν A
  add : ∀ ⦃A B⦄, A ∈ R → B ∈ R → Disjoint A B → ν (A ∪ B) = ν A + ν B

def Extends (M R : Set (Set Ω)) (μ ν : Set Ω → ℝ) : Prop :=
  Charge R ν ∧ ∀ A ∈ M, ν A = μ A

def AC (R : Set (Set Ω)) (ν τ : Set Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A ∈ R, τ A < δ → ν A < ε

/-- Positive charges are disjoint if their only common positive minorant is zero. -/
def Orthogonal (R : Set (Set Ω)) (ν τ : Set Ω → ℝ) : Prop :=
  ∀ ρ, Charge R ρ → (∀ A ∈ R, ρ A ≤ ν A) → (∀ A ∈ R, ρ A ≤ τ A) → ∀ A ∈ R, ρ A = 0

/-- Positive part of the principal band of τ, by double disjoint complement. -/
def InBand (R : Set (Set Ω)) (ν τ : Set Ω → ℝ) : Prop :=
  ∀ ψ, Charge R ψ → Orthogonal R τ ψ → Orthogonal R ν ψ

def BandDominated (M R : Set (Set Ω)) (μ : Set Ω → ℝ) : Prop :=
  ∃ τ, Charge R τ ∧ ∀ ν, Extends M R μ ν → InBand R ν τ

abbrev joinAlg (M N : Set (Set Ω)) := generateSetAlgebra (M ∪ N)
theorem join_algebra : IsSetAlgebra (joinAlg M N) := isSetAlgebra_generateSetAlgebra
theorem left_mem (a : A ∈ M) : A ∈ joinAlg M N :=
  self_subset_generateSetAlgebra (Or.inl a)
theorem right_mem (a : A ∈ N) : A ∈ joinAlg M N :=
  self_subset_generateSetAlgebra (Or.inr a)

namespace Charge
variable (v : Charge R ν) (r : IsSetAlgebra R)
include v r

theorem zero : ν ∅ = 0 := by
  have h := v.add r.empty_mem r.empty_mem (disjoint_empty _)
  rw [union_empty] at h
  linarith

theorem parts (ha : A ∈ R) (hb : B ∈ R) : ν (A ∩ B) + ν (A \ B) = ν A := by
  rw [← v.add (r.inter_mem ha hb) (r.sdiff_mem ha hb)
    (disjoint_sdiff_right.mono_left inter_subset_right), inter_union_sdiff]

theorem mono (ha : A ∈ R) (hb : B ∈ R) (sub : A ⊆ B) : ν A ≤ ν B := by
  have h := v.parts r hb ha
  rw [inter_eq_self_of_subset_right sub] at h
  exact le_trans (le_add_of_nonneg_right (v.nonneg (r.sdiff_mem hb ha))) h.le

theorem subadd (ha : A ∈ R) (hb : B ∈ R) : ν (A ∪ B) ≤ ν A + ν B := by
  rw [← union_sdiff_self, v.add ha (r.sdiff_mem hb ha) disjoint_sdiff_right]
  exact add_le_add_right (v.mono r (r.sdiff_mem hb ha) hb sdiff_subset) _

theorem cover (ha : A ∈ R) (hb : B ∈ R) {C : Set Ω} (hc : C ∈ R)
    (h : C ⊆ A ∪ B) : ν C ≤ ν A + ν B :=
  (v.mono r hc (r.union_mem ha hb) h).trans (v.subadd r ha hb)

end Charge

end Lipecki2018
