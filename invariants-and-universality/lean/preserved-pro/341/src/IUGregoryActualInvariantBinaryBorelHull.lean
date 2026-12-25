import IUPrintedAnalyticIndependentHullStock

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.Chapter4.Interval
open scoped Classical
universe v

/-- Binary avoidance uses the exact public two-separation hull at
each stage. Closing under the given Borel equivalence preserves the
same avoidance test, and an increasing ω union stays independent. -/
theorem actual_invariantAnalytic_pairAvoidance_borel_hull
    {X : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X) (mE : MeasurableSet {p : X × X | E.r p.1 p.2})
    (Bad : X → X → Prop) (mBad : MeasurableSet {p : X × X | Bad p.1 p.2})
    (sym : ∀ {x y},Bad x y → Bad y x)
    (inv : ∀ x x' y y', E.r x x' → E.r y y' → (Bad x y ↔ Bad x' y'))
    (A : Set X) (hA : AnalyticSet A) (free : ∀ x∈A,∀ y∈A,¬ Bad x y) :
    ∃ K : Set X,MeasurableSet K ∧ A ⊆ K ∧
      (∀ x∈K,∀ y,E.r x y → y∈K) ∧ (∀ x∈K,∀ y∈K,¬ Bad x y) := by
  let F (B : Set X) : Prop := ∀ x∈B,∀ y∈B,¬ Bad x y
  let BorelIndependent := {B : Set X // MeasurableSet B ∧ F B}
  let sat (B : Set X) := printedRelNeighbors E.r B
  have leSat (B : Set X) : B ⊆ sat B := fun x hx => ⟨x,hx,E.refl x⟩
  have satFree (B : Set X) (h : F B) : F (sat B) := by
    rintro _ ⟨x,hx,ex⟩ _ ⟨y,hy,ey⟩ bad
    exact h x hx y hy ((inv _ _ _ _ ex ey).mpr bad)
  have exStep (B : BorelIndependent) :
      ∃ C : BorelIndependent, sat B.val ⊆ C.val := by
    obtain ⟨C,mC,hC,freeC⟩ := printedAnalytic_independent_borel_hull mBad sym
      (printedRelNeighbors_analytic mE B.property.1.analyticSet)
      (satFree B.val B.property.2)
    exact ⟨⟨C,mC,freeC⟩,hC⟩
  let extend (B : BorelIndependent) : BorelIndependent := (exStep B).choose
  obtain ⟨B,mB,hB,fB⟩ := printedAnalytic_independent_borel_hull mBad sym hA free
  let base : BorelIndependent := ⟨B,mB,fB⟩
  let stage : ℕ → BorelIndependent := Nat.rec base (fun _ C => extend C)
  have extendSat (n : ℕ) : sat (stage n).val ⊆ (stage (n+1)).val :=
    (exStep (stage n)).choose_spec
  have grow (n : ℕ) : (stage n).val ⊆ (stage (n+1)).val :=
    (leSat (stage n).val).trans (extendSat n)
  have mono : Monotone (fun n => (stage n).val) := monotone_nat_of_le_succ grow
  let K := ⋃ n : ℕ,(stage n).val
  refine ⟨K,MeasurableSet.iUnion (fun n => (stage n).property.1),?_,?_,?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨0,hB hx⟩
  · intro x hx y hxy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1,extendSat n ⟨x,hn,hxy⟩⟩
  · intro x hx y hy bad
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hy
    have nx := mono (le_max_left n m) hn
    have ny := mono (le_max_right n m) hm
    exact (stage (max n m)).property.2 x nx y ny bad

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_invariantAnalytic_pairAvoidance_borel_hull
