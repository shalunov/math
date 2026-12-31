module
public import IUCompleteComponents1062Stock

/-!
The one-space statement at inv:jaffe:equivalence in InvariantChoice.tex.
The only measures used in the optimizations are the given marginals
and the original coupling laws. A maximizing event is Borel on X.
-/
public section
open Set MeasureTheory
open InvariantsUniversality.InvariantChoice.ObservableOrder
open InvariantsUniversality.InvariantChoice.CompleteComponents
open InvariantsUniversality.Transport.SharpRepair

namespace InvariantsUniversality.InvariantChoice.Jaffe

variable {X : Type*} {R : Set (X × X)}

/-- Three consecutive edges in the alternating bipartite path give
one edge by symmetry at the middle step and transitivity. -/
theorem three_edge (h : Equivalence (fun x y => (x, y) ∈ R)) : ThreeEdgeCompletion R :=
  fun _ _ _ _ u v w => h.trans (h.trans u (h.symm v)) w

variable [MeasurableSpace X]

/-- The diagonal identifies the two events pointwise, before taking measures. -/
theorem compatible_iff (h : Equivalence (fun x y => (x, y) ∈ R)) (A B : Set X) :
    CompatibleBorelPair R A B ↔
      A = B ∧ MeasurableSet A ∧ ∀ x y, (x, y) ∈ R → (x ∈ A ↔ y ∈ A) := by
  constructor
  · rintro ⟨ha, _, e⟩
    have eq : A = B := Set.ext fun x => e (x, x) (h.refl x)
    subst B
    exact ⟨rfl, ha, fun x y => e (x, y)⟩
  rintro ⟨rfl, ha, inv⟩
  exact ⟨ha, ha, fun z => inv z.1 z.2⟩

variable [StandardBorelSpace X]

/-- Analytic relations and their complements are measurable in the
completion of each law. The product Borel structure is left unchanged. -/
theorem completed_events (a : AnalyticPresentedSet R)
    (p : Measure (X × X)) [IsFiniteMeasure p] :
    NullMeasurableSet R p ∧ NullMeasurableSet Rᶜ p := by
  let := upgradeStandardBorel X
  have e := analytic_nullMeasurableSet p (analyticPresentedSet_exact.mp a)
  exact ⟨e, e.compl⟩

/-- Jaffe, Conjecture 1.1. Both extrema are attained for analytic
equivalences, with one invariant Borel set and both marginals fixed. -/
theorem conjecture_1_1 (R : Set (X × X)) (a : AnalyticPresentedSet R)
    (h : Equivalence (fun x y => (x, y) ∈ R))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ (P : ObservableCoupling μ ν) (A : Set X),
      MeasurableSet A ∧
      (∀ x y, (x, y) ∈ R → (x ∈ A ↔ y ∈ A)) ∧
      P.law.real Rᶜ = |μ.real A - ν.real A| ∧
      (∀ Q : ObservableCoupling μ ν, P.law.real Rᶜ ≤ Q.law.real Rᶜ) ∧
      ∀ B : Set X, MeasurableSet B →
        (∀ x y, (x, y) ∈ R → (x ∈ B ↔ y ∈ B)) →
        |μ.real B - ν.real B| ≤ |μ.real A - ν.real A| := by
  have both := (printed_complete_components_10_6_2 R a).mpr (three_edge h)
  obtain ⟨P, A, B, c, e, low, high⟩ := both μ ν
  obtain ⟨eq, ha, inv⟩ := (compatible_iff h A B).mp c
  subst B
  refine ⟨P, A, ha, inv, e, low, fun D hd d => ?_⟩
  exact high D D ((compatible_iff h D D).mpr ⟨rfl, hd, d⟩)

/-- Agreement on every invariant Borel event is equivalent to existence
of a coupling giving actual measure zero to the complement of R. -/
theorem carried_iff (R : Set (X × X)) (a : AnalyticPresentedSet R)
    (h : Equivalence (fun x y => (x, y) ∈ R))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∃ P : ObservableCoupling μ ν, P.law Rᶜ = 0) ↔
      ∀ B : Set X, MeasurableSet B →
        (∀ x y, (x, y) ∈ R → (x ∈ B ↔ y ∈ B)) → μ B = ν B := by
  obtain ⟨P, A, ha, inv, eq, low, high⟩ := conjecture_1_1 R a h μ ν
  constructor
  · rintro ⟨Q, q⟩ B hb b
    have z := (measureReal_eq_zero_iff (measure_ne_top Q.law Rᶜ)).mpr q
    have le := (high B hb b).trans (eq.symm.le.trans ((low Q).trans z.le))
    have e := sub_eq_zero.mp (abs_eq_zero.mp (le.antisymm (abs_nonneg _)))
    exact (measureReal_eq_measureReal_iff (measure_ne_top μ B) (measure_ne_top ν B)).mp e
  intro agree
  have e := (measureReal_eq_measureReal_iff (measure_ne_top μ A) (measure_ne_top ν A)).mpr
    (agree A ha inv)
  refine ⟨P, (measureReal_eq_zero_iff (measure_ne_top P.law Rᶜ)).mp ?_⟩
  rw [eq, e, sub_self, abs_zero]

/-- Under the original Borel hypothesis the minimum of the loss values
and the maximum of the invariant discrepancies have a common witness. -/
theorem borel_conjecture_1_1 (R : Set (X × X)) (a : MeasurableSet R)
    (h : Equivalence (fun x y => (x, y) ∈ R))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ t : ℝ, IsLeast (range fun P : ObservableCoupling μ ν => P.law.real Rᶜ) t ∧
      IsGreatest {d : ℝ | ∃ A : Set X, MeasurableSet A ∧
        (∀ x y, (x, y) ∈ R → (x ∈ A ↔ y ∈ A)) ∧ |μ.real A - ν.real A| = d} t := by
  have an : AnalyticPresentedSet R := by
    let := upgradeStandardBorel X
    exact analyticPresentedSet_exact.mpr a.analyticSet
  obtain ⟨P, A, ha, inv, eq, low, high⟩ := conjecture_1_1 R an h μ ν
  refine ⟨P.law.real Rᶜ, ⟨⟨P, rfl⟩, ?_⟩, ⟨A, ha, inv, eq.symm⟩, ?_⟩
  · rintro _ ⟨Q, rfl⟩
    exact low Q
  rintro _ ⟨B, hb, b, rfl⟩
  exact (high B hb b).trans_eq eq.symm

end InvariantsUniversality.InvariantChoice.Jaffe
