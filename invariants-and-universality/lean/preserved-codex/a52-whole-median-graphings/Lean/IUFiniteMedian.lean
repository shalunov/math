import IUAnchors
import IUReverse
import IUUnion
import IUActions

/-!
Theorem A.5.2, the Borel-label criterion and the action corollary.
Every component, including a singleton, lives in the given graph.
There is no invariant measure, null set or smooth component quotient.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]
variable [StandardBorelSpace X]

variable {D : ℕ}

/-- Uniform amenability of median graphings. The last implication
gives both the support improvement and the sharp Borel partitions.
The single-graph assertion about finite classes uses the same union
theorem as the action corollary. -/
theorem finite_dimensional_median_graphings (adj : BorelRel G.Adj)
    (bd : DegreeBound G) (M : Median G) (cub : CubeBound G D) :
    (UAmenable G ↔ asdimB G < ⊤) ∧
    (asdimB G < ⊤ ↔ asdimB G = asdim G ∧ asdim G ≤ (D : ℕ∞)) ∧
    (UAmenable G → UniformRows G ∧ BAsdimLE G D ∧ Hyperfinite G.Reachable) := by
  let B := bd.bg adj
  have finite : UAmenable G → asdimB G < ⊤ :=
    fun h => (dimension_le (median_bound B bd M cub h)).trans_lt (by simp)
  refine ⟨⟨finite,fun h => (bounded_rows B h).forget⟩,
    ⟨fun h => ⟨compare B h,ordinarySharp M cub⟩,?_⟩,
    fun h => ⟨bounded_rows B (finite h),median_bound B bd M cub h,
      single_hyperfinite B (finite h)⟩⟩
  rintro ⟨eq,upper⟩
  rw [eq]
  exact upper.trans_lt (by simp)

/-- A genuine bounded-change version. Neither the cubical dimensions
nor the degree bounds have to be common to the stages. -/
theorem median_union (Gs : ℕ → SimpleGraph X) (a : ∀ n, BorelRel (Gs n).Adj)
    (b : ∀ n, DegreeBound (Gs n)) (M : ∀ n, Median (Gs n))
    (D : ∀ n, ∃ d, CubeBound (Gs n) d) (u : ∀ n, UAmenable (Gs n))
    (ch : ∀ n, BoundedChange (Gs n) (Gs (n+1))) :
    Hyperfinite (fun x y => ∃ n, (Gs n).Reachable x y) := by
  apply bounded_change_union Gs (fun n => (b n).bg (a n)) ch
  intro n
  obtain ⟨d,hd⟩ := D n
  exact (finite_dimensional_median_graphings (a n) (b n) (M n) hd).1.mp (u n)

theorem median_exhaustion (Gs : ℕ → SimpleGraph X) {E : X → X → Prop}
    (a : ∀ n, BorelRel (Gs n).Adj) (M : ∀ n, Median (Gs n))
    (D : ∀ n, ∃ d, CubeBound (Gs n) d)
    (rows : ∀ n, DegreeBound (Gs n) ∧ UAmenable (Gs n))
    (inc : ∀ n, Gs n ≤ Gs (n+1))
    (ex : ∀ x y, (∃ n, (Gs n).Reachable x y) ↔ E x y) :
    Hyperfinite E := by
  have h := median_union Gs a (fun n => (rows n).1) M D (fun n => (rows n).2)
    (fun n => inclusion_change (inc n))
  have e : (fun x y => ∃ n, (Gs n).Reachable x y) = E :=
    funext fun x => funext fun y => propext (ex x y)
  exact e ▸ h

variable {Γ : Type*} [Group Γ] [Countable Γ]

/-- Labeled stages suffice even without any action. -/
theorem labeled_exhaustion (am : Amenable Γ) (Gs : ℕ → SimpleGraph X)
    {E : X → X → Prop} (a : ∀ n, BorelRel (Gs n).Adj) (M : ∀ n, Median (Gs n))
    (D : ∀ n, ∃ d, CubeBound (Gs n) d)
    (lab : ∀ n, Labeled (Gs n) Γ) (inc : ∀ n, Gs n ≤ Gs (n+1))
    (ex : ∀ x y, (∃ n, (Gs n).Reachable x y) ↔ E x y) :
    Hyperfinite E :=
  median_exhaustion Gs a M D (fun n => finite_labels am (a n) (lab n)) inc ex

variable [MulAction Γ X]

/-- The printed action corollary, for a countable group acting by
Borel automorphisms, with arbitrary stabilizers. -/
theorem action_exhaustion (am : Amenable Γ) (act : BorelAction Γ X)
    (Gs : ℕ → SimpleGraph X) (a : ∀ n, BorelRel (Gs n).Adj) (M : ∀ n, Median (Gs n))
    (D : ∀ n, ∃ d, CubeBound (Gs n) d) (f : ∀ n, Translates Γ (Gs n))
    (inc : ∀ n, Gs n ≤ Gs (n+1))
    (ex : ∀ x y, (∃ n, (Gs n).Reachable x y) ↔ Orbit Γ x y) :
    Hyperfinite (Orbit Γ : X → X → Prop) :=
  median_exhaustion Gs a M D (fun n => finite_translates act am (a n) (f n)) inc ex

end IUMedian
