import CountableJunctionPrintedEndpoint

section

open Set Function Ordinal MeasureTheory MeasurableSpace ProbabilityTheory
open InvariantsUniversality.Chapter4 InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Transport.Transfer InvariantsUniversality.Transport.JunctionGeometry
open scoped ENNReal ProbabilityTheory Classical Topology

namespace InvariantsUniversality.Transport.CountableJunction

universe ux

/-- The book's chosen actual countable jump presentation. The ladder
schedule is constructed from countability and is never a premise. -/
abbrev CanonicalJunctionRankDegree {a : Ordinal.{ux}} (hc : Countable (Iio a))
    {Z : Type*} [MeasurableSpace Z] (F : Setoid Z) : Prop :=
  let M := instantiatedPrintedIntervalTheorem a hc
  Chapter1.Reduces (FS M.L a).rel F.r ∧ Chapter1.Reduces F.r (FS M.L a).rel

section

variable {I V : Type*} [Countable I] [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  [TopologicalSpace (∀ d,X d)] [PolishSpace (∀ d,X d)] [BorelSpace (∀ d,X d)]
  {r : I} {H : HeadExhaustion I} (E : EnumeratedJunction G C r H)
variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]

theorem EnumeratedJunction.canonical_countable_junction_common_copy_regret
    (hG : G.IsTree)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d,∃ i,d∈C i)
    (hCons : ∀ i j, G.Adj i j →
      (μ i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)))
    (hr : ∀ n,r∈H.head n) (hc : ∀ n,(G.induce (H.head n : Set I)).Connected)
    (default : ∀ d,X d)
    (hCut : ∀ ε : ℝ≥0∞, 0<ε → ∃ (n : ℕ) (M : ℝ≥0∞), 1≤M ∧ M≠∞ ∧
      replayExcess (actualJunctionFamily C μ)
        (fun π ↦ E.onOriginalCliques.physicalReplay
          (fun j ↦ (μ (E.e j)).toMeasure) (E.headIndex n) π.toMeasure) M≤ε)
    (F : Setoid Z) (hF : MeasurableSet {p : Z×Z | F.r p.1 p.2})
    {a : Ordinal.{ux}} (hCount : Countable (Iio a)) (ha : 0<a)
    (hDegree : CanonicalJunctionRankDegree hCount F) :
    let S := actualJunctionFamily C μ
    let B := ⋃ n,headBad C (fun j ↦ (μ j).toMeasure) G (H.head n)
    let b := ⨆ π : S,π.val.toMeasure B
    let loss (R : InvariantRewardBank (Ω := ∀ d,X d) F) :=
      ⨅ c : FullPhysicalParameterCopy F, ⨅ π : S, actualCommonCopyRegret S R c.val π.val
    ((⨆ R,loss R)=b ∧
      (0<b → ∃ R, (∀ z x,(R.reward z).val x=0 ∨ (R.reward z).val x=1) ∧
        (∀ z,IsGreatest ((fun π ↦ Quotas.scoreRead π (R.reward z)) '' S) b) ∧ loss R=b)) ∧
      (0<b → PrintedPhysicalPhaseSimplex S B b) := by
  exact E.printed_countable_junction_common_copy_regret μ hG hRI cov hCons hr hc default hCut
    F hF hCount ha (instantiatedPrintedIntervalTheorem _ hCount) hDegree

end

section

variable {I V : Type*} [Fintype I] [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  [TopologicalSpace (∀ d,X d)] [PolishSpace (∀ d,X d)] [BorelSpace (∀ d,X d)]
variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]

theorem canonical_finite_junction_common_copy_regret
    (hG : G.IsTree)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d,∃ i,d∈C i)
    (hCons : ∀ i j, G.Adj i j →
      (μ i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)))
    (default : ∀ d,X d) (r : I)
    (F : Setoid Z) (hF : MeasurableSet {p : Z×Z | F.r p.1 p.2})
    {a : Ordinal.{ux}} (hCount : Countable (Iio a)) (ha : 0<a)
    (hDegree : CanonicalJunctionRankDegree hCount F) :
    let S := actualJunctionFamily C μ
    let B := junctionBadEvent G C (fun j ↦ (μ j).toMeasure)
    let b := ⨆ π : S,π.val.toMeasure B
    let loss (R : InvariantRewardBank (Ω := ∀ d,X d) F) :=
      ⨅ c : FullPhysicalParameterCopy F, ⨅ π : S, actualCommonCopyRegret S R c.val π.val
    ((⨆ R,loss R)=b ∧
      (0<b → ∃ R, (∀ z x,(R.reward z).val x=0 ∨ (R.reward z).val x=1) ∧
        (∀ z,IsGreatest ((fun π ↦ Quotas.scoreRead π (R.reward z)) '' S) b) ∧ loss R=b)) ∧
      (0<b → PrintedPhysicalPhaseSimplex S B b) := by
  exact printed_finite_junction_common_copy_regret μ hG hRI cov hCons default r
    F hF hCount ha (instantiatedPrintedIntervalTheorem _ hCount) hDegree

end

#print axioms EnumeratedJunction.canonical_countable_junction_common_copy_regret
#print axioms canonical_finite_junction_common_copy_regret

end InvariantsUniversality.Transport.CountableJunction

end
