import ColoringArm
import Mathlib.Computability.RE
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Compactness.SigmaCompact

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open MeasureTheory InvariantsUniversality.HKLColoring
open scoped ENNReal

namespace Brief922

abbrev X := ℕ → ℕ
abbrev S := List ℕ

def pref (x : X) (n : ℕ) : S := (List.range n).map x

def rc (N : Set X) : Prop :=
  ∃ t : S → Prop, ComputablePred t ∧
    ∀ x, x ∈ N ↔ ∀ n, t (pref x n)

def an (P : X → X → Prop) : Prop :=
  ∃ t : S × S × S → Prop, ComputablePred t ∧
    ∀ x y, P x y ↔
      ∃ z : X, ∀ n, t (pref x n, pref y n, pref z n)

def delta (P : X → X → Prop) : Prop :=
  an P ∧ an (fun x y => ¬ P x y)

abbrev K := S × ℕ × ℕ

def anNat (A : K → Prop) : Prop :=
  ∃ t : K × S → Prop, ComputablePred t ∧
    ∀ k, A k ↔ ∃ z : X, ∀ n, t (k, pref z n)

def cut (μ : Measure X) (k : K) : Prop :=
  (k.2.1 : ℝ≥0∞) / ((k.2.2 : ℝ≥0∞) + 1) <
    μ {x | pref x k.1.length = k.1}

def eff (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧
    anNat (cut μ) ∧ anNat (fun k => ¬cut μ k)

def good (P : X → X → Prop) : Prop :=
  (∃ μ : Measure X, eff μ ∧ ∀ x, 0 < μ {y | P x y}) ∨
  (∀ x, ¬IsMeagre {y | P x y}) ∨
  (∀ x, (Set.Nonempty {y | P x y}) ∧
    IsSigmaCompact {y | P x y})

def goal : Prop :=
  ∃ (E : Setoid X) (N : Set X),
    delta E.r ∧ ¬Smooth E ∧ rc N ∧
    (∀ x y, E.r x y → x ∈ N → y ∈ N) ∧
    ¬ Smooth (Setoid.comap (fun x : N => x.val) E) ∧
    ∀ P : X → X → Prop, delta P →
      (∀ x y, E.r x y → P x = P y) → good P →
      ∃ s : X → X, delta (fun x y => s x = y) ∧
        (∀ x, P x (s x)) ∧
        (∀ x y, E.r x y → s x = s y) ∧
        ∃ a : X, ∀ x ∈ N, s x = a

end Brief922
